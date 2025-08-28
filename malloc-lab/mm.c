/*
 * mm-naive.c - The fastest, least memory-efficient malloc package.
 *
 * In this naive approach, a block is allocated by simply incrementing
 * the brk pointer.  A block is pure payload. There are no headers or
 * footers.  Blocks are never coalesced or reused. Realloc is
 * implemented directly using mm_malloc and mm_free.
 *
 * NOTE TO STUDENTS: Replace this header comment with your own header
 * comment that gives a high level description of your solution.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * NOTE TO STUDENTS: Before you do anything else, please
 * provide your team information in the following struct.
 ********************************************************/
team_t team = {
    /* Team name */
    "ateam",
    /* First member's full name */
    "Harry Bovik",
    /* First member's email address */
    "bovik@cs.cmu.edu",
    /* Second member's full name (leave blank if none) */
    "",
    /* Second member's email address (leave blank if none) */
    ""};

/* single word (4) or double word (8) alignment */
#define ALIGNMENT 8

/* rounds up to the nearest multiple of ALIGNMENT */
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))

/* Word and header/footer size (bytes) */
#define WSIZE 4

/* Double word size (bytes) */
#define DSIZE 8

/* Extend heap by this amount (bytes) */
#define CHUNKSIZE (1<<12)                                                   

#define MAX(x, y) ((x) > (y) ? (x) : (y))
#define MIN(x, y) ((x) < (y) ? (x) : (y))                    

/* Pack a size and allocated bit into a word */
#define PACK(size, alloc) ((size) | (alloc))                                

/* Read a word at address p */
#define GET(p) (*(unsigned int *)(p))       

/* Write a word at address p */
#define PUT(p, val) (*(unsigned int *)(p) = (val))                          

/* Read the size field from address p */
#define GET_SIZE(p) (GET(p) & ~0x7)                               

/* Read the allocated field from address p */
#define GET_ALLOC(p) (GET(p) & 0x1)                                         

/* Given block ptr, compute address of its header */
#define HDRP(ptr) ((char *)(ptr) - WSIZE)                           

/* Given block ptr, compute address of its footer */
#define FTRP(ptr) ((char *)(ptr) + GET_SIZE(HDRP(ptr)) - DSIZE)                

/* Given block ptr, compute address of next block */
#define NEXT_BLKP(ptr) ((char *)(ptr) + GET_SIZE(((char *)(ptr) - WSIZE)))     

/* Given block ptr, compute address of previous block */
#define PREV_BLKP(ptr) ((char *)(ptr) - GET_SIZE(((char *)(ptr) - DSIZE)))


/* for explicit free list */
/* Given free block ptr, compute address of predecessor pointer */
#define PRED_PTR(ptr) ((char *)(ptr))
/* Given free block ptr, compute address of successor pointer */
#define SUCC_PTR(ptr) ((char *)(ptr) + DSIZE)

/* Given free block ptr, get predecessor free block ptr */
#define PRED(ptr) (*(char **)(PRED_PTR(ptr)))
/* Given free block ptr, get successor free block ptr */
#define SUCC(ptr) (*(char **)(SUCC_PTR(ptr)))

/* Given free block ptr, set predecessor free block ptr */
#define SET_PRED(ptr, pred_ptr) (PRED(ptr) = (pred_ptr))
/* Given free block ptr, set successor free block ptr */
#define SET_SUCC(ptr, succ_ptr) (SUCC(ptr) = (succ_ptr))


static char* heap_listp = NULL;
/* for next-fit */
//static char* next_ptr = NULL;
/* for explicit free list */
static char* free_listp = NULL;


/* removing a node from a free list */
static void remove_node(void* ptr)
{
    if (NULL != PRED(ptr))
    {
        SET_SUCC(PRED(ptr), SUCC(ptr));
    }
    else
    {
        free_listp = SUCC(ptr);
    }

    if (NULL != SUCC(ptr))
    {
        SET_PRED(SUCC(ptr), PRED(ptr));
    }
}

/* Adding a node to the front of a free list (LIFO) */
static void insert_node(void* ptr)
{
    SET_SUCC(ptr, free_listp);

    if (NULL != free_listp)
    {
        SET_PRED(free_listp, ptr);
    }

    SET_PRED(ptr, NULL);

    free_listp = ptr;
}

/*
 * coalesce - coalesce free blocks
 */
static void* coalesce(void* ptr)
{
    /* for implicit free list */
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(ptr)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(ptr)));
    size_t size = GET_SIZE(HDRP(ptr));

    /* Case 1 */
    if (prev_alloc && next_alloc)
    {
        /* for explicit free list*/
        insert_node(ptr);

        return ptr;
    }
    /* Case 2 */
    else if (prev_alloc && !next_alloc)
    {
        /* for next-fit. If next_ptr is pointing to the block after the current one, it should be made to point to the current block */
        // if (next_ptr == NEXT_BLKP(ptr))
        // {
        //     next_ptr = ptr;
        // }

        /* for explicit free list */
        remove_node(NEXT_BLKP(ptr));

        size += GET_SIZE(HDRP(NEXT_BLKP(ptr)));

        PUT(HDRP(ptr), PACK(size, 0));
        PUT(FTRP(ptr), PACK(size, 0));
    }
    /* Case 3 */
    else if (!prev_alloc && next_alloc)
    {
        /* for next-fit. If next_ptr is pointing to the current block, it should be made to point to the previous block */
        // if (next_ptr == ptr)
        // {
        //     next_ptr = PREV_BLKP(ptr);
        // }

        /* for explicit free list */
        remove_node(PREV_BLKP(ptr));

        size += GET_SIZE(FTRP(PREV_BLKP(ptr)));

        PUT(HDRP(PREV_BLKP(ptr)), PACK(size, 0));
        PUT(FTRP(ptr), PACK(size, 0));
        
        ptr = PREV_BLKP(ptr);
    }
    /* Case 4 */
    else
    {
        /* for next-fit. If next_ptr is pointing to the current block or the next block, it should be made to point to the previous block */
        // if ((next_ptr == ptr) || (next_ptr == NEXT_BLKP(ptr)))
        // {
        //     next_ptr = PREV_BLKP(ptr);
        // }

        /* for explicit free list */
        remove_node(PREV_BLKP(ptr));
        remove_node(NEXT_BLKP(ptr));

        size += (GET_SIZE(HDRP(PREV_BLKP(ptr))) + GET_SIZE(HDRP(NEXT_BLKP(ptr))));

        PUT(HDRP(PREV_BLKP(ptr)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(ptr)), PACK(size, 0));

        ptr = PREV_BLKP(ptr);
    }

    /* for explicit free list*/
    insert_node(ptr);

    return ptr;
}

/*
 * extend_heap - extend the heap
 */
static void* extend_heap(size_t words)
{
    void* bp;
    /* Allocate an even number of words to maintain alignment */
    size_t size = ALIGN(words * WSIZE);

    if (((void*)-1) == (bp = mem_sbrk(size)))
    {
        return NULL;
    }

    /* Initialize free block header/footer and the epilogue header */
    /* Free block header */
    PUT(HDRP(bp), PACK(size, 0));
    /* Free block footer */
    PUT(FTRP(bp), PACK(size, 0));
    /* New epilogue header */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));

    /* Coalesce if the previous block was free */
    bp = coalesce(bp);

    /* for next-fit */
    //next_ptr = bp;

    return bp;
}

/*
 * mm_init - initialize the malloc package.
 */
int mm_init(void)
{
    /* Create the initial empty heap */
    if (((void*)-1) == (heap_listp = mem_sbrk(4 * WSIZE)))
    {
        return -1;
    }

    /* Alignment padding */
    PUT(heap_listp, 0);                                 
    /* Prologue header */
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1));      
    /* Prologue footer */
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1));      
    /* Epilogue header */
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));          

    heap_listp += (2 * WSIZE);
    
    /* for next-fit */
    //next_ptr = heap_listp;

    /* for explicit free list */
    free_listp = NULL;

    /* Extend the empty heap with a free block of CHUNKSIZE bytes */
    if (NULL == extend_heap(CHUNKSIZE / WSIZE))
    {
        return -1;
    }

    return 0;
}

/*
 * find_fit - Find a suitable free block
 */
static void* find_fit(size_t asize)
{
    void* start_ptr = NULL;

    /* implicit free list
    // first-fit
    // start_ptr = heap_listp;

    // while (0 < GET_SIZE(HDRP(start_ptr)))
    // {
    //     if (!GET_ALLOC(HDRP(start_ptr)) && (asize <= GET_SIZE(HDRP(start_ptr))))
    //     {
    //         return start_ptr;
    //     }

    //     start_ptr = NEXT_BLKP(start_ptr);
    // }

    // // No Fit
    // return NULL;

    // next-fit
    // start_ptr = next_ptr;

    // while (0 < GET_SIZE(HDRP(start_ptr)))
    // {
    //     if (!GET_ALLOC(HDRP(start_ptr)) && (asize <= GET_SIZE(HDRP(start_ptr))))
    //     {
    //         next_ptr = start_ptr;
    //         return start_ptr;
    //     }

    //     start_ptr = NEXT_BLKP(start_ptr);
    // }

    // start_ptr = heap_listp;

    // while (next_ptr != start_ptr)
    // {
    //     if (!GET_ALLOC(HDRP(start_ptr)) && (asize <= GET_SIZE(HDRP(start_ptr))))
    //     {
    //         next_ptr = start_ptr;
    //         return start_ptr;
    //     }

    //     start_ptr = NEXT_BLKP(start_ptr);
    // }

    // // No fit
    // return NULL;

    // best-fit
    // void* best_ptr = NULL;

    // start_ptr = heap_listp;

    // while (0 < GET_SIZE(HDRP(start_ptr)))
    // {
    //     if (!GET_ALLOC(HDRP(start_ptr)) && (asize <= GET_SIZE(HDRP(start_ptr))))
    //     {
    //         if ((NULL == best_ptr) || (GET_SIZE(HDRP(start_ptr)) < GET_SIZE(HDRP(best_ptr))))
    //         {
    //             best_ptr = start_ptr;
    //         }
    //     }

    //     start_ptr = NEXT_BLKP(start_ptr);
    // }

    // // If no fit, return NULL
    // return best_ptr;
    */

    // explicit free list 
    // first-fit
    // start_ptr = free_listp;

    // while (NULL != start_ptr)
    // {
    //     if (asize <= GET_SIZE(HDRP(start_ptr)))
    //     {
    //         return start_ptr;
    //     }

    //     start_ptr = SUCC(start_ptr);
    // }

    // /* If no fit */
    // return NULL;

    // next-fit


    // best-fit
    void* best_ptr = NULL;

    start_ptr = free_listp;

    while (NULL != start_ptr)
    {
        if (asize <= GET_SIZE(HDRP(start_ptr)))
        {
            if ((NULL == best_ptr) || (GET_SIZE(HDRP(start_ptr)) < GET_SIZE(HDRP(best_ptr))))
            {
                best_ptr = start_ptr;
            }
        }

        start_ptr = SUCC(start_ptr);
    }

    // If no fit, return NULL
    return best_ptr;
}

/*
 * place - Store data in a free block and transition it to an allocated state
 */
static void place(void* ptr, size_t asize)
{
    // current free block size
    size_t csize = GET_SIZE(HDRP(ptr));

    // If remaining space after allocation is greater than or equal to the minimum allocation block size (16 bytes)
    //if ((csize - asize) >= (2 * DSIZE))
    if ((csize - asize) >= (3 * DSIZE))
    {
        PUT(HDRP(ptr), PACK(asize, 1));
        PUT(FTRP(ptr), PACK(asize, 1));

        ptr = NEXT_BLKP(ptr);

        PUT(HDRP(ptr), PACK((csize - asize), 0));
        PUT(FTRP(ptr), PACK((csize - asize), 0));

        /* for explicit free list */
        /* Adding the remaining block from a split to the free list */
        coalesce(ptr);
    }
    else
    {
        PUT(HDRP(ptr), PACK(csize, 1));
        PUT(FTRP(ptr), PACK(csize, 1));
    }
}

/*
 * mm_malloc - Allocate a block by incrementing the brk pointer.
 *     Always allocate a block whose size is a multiple of the alignment.
 */
void *mm_malloc(size_t size)
{
    /* Ignore spurious requests */
    if (0 == size)
    {
        return NULL;
    }

    /* Amount to extend heap if no fit */
    size_t extendsize;

    char* ptr;

    /* Adjust block size to include overhead and alignment reqs */
    // for implicit free list
    // size_t asize = ALIGN(size + DSIZE);
    // for explicit free list
    size_t asize = MAX(ALIGN(size + DSIZE), 3 * DSIZE);

    /* Search the free list for a fit */
    if (NULL != (ptr = find_fit(asize)))
    {
        /* for explicit free list */
        /* Removing an allocated block from the free list */
        remove_node(ptr);

        place(ptr, asize);

        return ptr;
    }

    /* No fit found. Get more memory and place the block */
    extendsize = MAX(asize, CHUNKSIZE);

    if (NULL == (ptr = extend_heap(extendsize / WSIZE)))
    {
        return NULL;
    }

    /* for explicit free list */
    /* Removing an allocated block from the free list */
    remove_node(ptr);

    place(ptr, asize);

    return ptr;
}

/*
 * mm_free - Freeing a block does nothing.
 */
void mm_free(void *ptr)
{
    size_t size = GET_SIZE(HDRP(ptr));

    PUT(HDRP(ptr), PACK(size, 0));
    PUT(FTRP(ptr), PACK(size, 0));

    coalesce(ptr);
}

/*
 * mm_realloc - Implemented simply in terms of mm_malloc and mm_free
 */
void *mm_realloc_before_fix(void *ptr, size_t size)
{
    /* If ptr is NULL, malloc is performed */
    if (NULL == ptr)
    {
        return mm_malloc(size);
    }

    /* If size is zero, free the memory */
    if (!size)
    {
        mm_free(ptr);

        return NULL;
    }

    /* Adjusted block size */
    size_t old_size = GET_SIZE(HDRP(ptr));
    /* Adjust block size to include overhead and alignment reqs */
    // for implicit free list
    // size_t new_asize = ALIGN(size + DSIZE);
    size_t new_asize = MAX(ALIGN(size + DSIZE), 3 * DSIZE);

    void* new_area_ptr = NULL;

    /* If new size is less than or equal to current block's size */
    if (new_asize <= old_size)
    {
        /* If difference between new_size and old_size is greater than minimum block size */
        place(ptr, new_asize);

        return ptr;
    }
    /* If new size is more than to current block's size */
    else
    {
        size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(ptr)));
        size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(ptr)));
        size_t prev_size = GET_SIZE(FTRP(PREV_BLKP(ptr)));
        size_t next_size = GET_SIZE(HDRP(NEXT_BLKP(ptr)));

        size_t temp_size = old_size;
        size_t copy_size = old_size - DSIZE;

        if (!next_alloc && (new_asize <= (old_size + next_size)))
        {
            temp_size += next_size;

            /* for explicit free list */
            remove_node(NEXT_BLKP(ptr));

            PUT(HDRP(ptr), PACK(temp_size, 1));
            PUT(FTRP(ptr), PACK(temp_size, 1));

            /* for next-fit. If next_ptr is pointing to the block after the current one, it should be made to point to the current block */
            // if (next_ptr == NEXT_BLKP(ptr))
            // {
            //     next_ptr = ptr;
            // }

            place(ptr, new_asize);
            
            return ptr;
        }
        else if (!prev_alloc && (new_asize <= (old_size + prev_size)))
        {
            temp_size += prev_size;

            new_area_ptr = PREV_BLKP(ptr);

            /* for explicit free list */
            remove_node(PREV_BLKP(ptr));

            PUT(HDRP(new_area_ptr), PACK(temp_size, 1));
            PUT(FTRP(new_area_ptr), PACK(temp_size, 1));

            memcpy(new_area_ptr, ptr, copy_size);

            /* for next-fit. If next_ptr is pointing to the current block, it should be made to point to the previous block */
            // if (next_ptr == ptr)
            // {
            //     next_ptr = new_area_ptr;
            // }

            place(new_area_ptr, new_asize);

            return new_area_ptr;
        }
        else if ((!prev_alloc && !next_alloc) && (new_asize <= (old_size + prev_size + next_size)))
        {
            temp_size += (prev_size + next_size);

            new_area_ptr = PREV_BLKP(ptr);

            /* for explicit free list */
            remove_node(PREV_BLKP(ptr));
            remove_node(NEXT_BLKP(ptr));

            PUT(HDRP(new_area_ptr), PACK(temp_size, 1));
            PUT(FTRP(new_area_ptr), PACK(temp_size, 1));

            memcpy(new_area_ptr, ptr, copy_size);

            /* for next-fit. If next_ptr is pointing to the current block or the next block, it should be made to point to the previous block */
            // if ((next_ptr == ptr) || (next_ptr == NEXT_BLKP(ptr)))
            // {
            //     next_ptr = new_area_ptr;
            // }

            place(new_area_ptr, new_asize);

            return new_area_ptr;
        }
        /* If the current block is the last block of the heap, expand the heap by the required size */
        else if (!GET_SIZE(HDRP(NEXT_BLKP(ptr))))
        {
            temp_size = new_asize - old_size;

            if (((void*) - 1) == (new_area_ptr = mem_sbrk(temp_size)))
            {
                return NULL;
            }

            PUT(HDRP(ptr), PACK(new_asize, 1));
            PUT(FTRP(ptr), PACK(new_asize, 1));

            PUT(HDRP(NEXT_BLKP(ptr)), PACK(0, 1));

            return ptr;
        }
        else
        {
            if (NULL == (new_area_ptr = mm_malloc(size)))
            {
                return NULL;
            }
            
            memcpy(new_area_ptr, ptr, copy_size);
            
            mm_free(ptr);
            
            return new_area_ptr;
        }
    }
}

void *mm_realloc(void *ptr, size_t size)
{
    /* If ptr is NULL, malloc is performed */
    if (NULL == ptr)
    {
        return mm_malloc(size);
    }

    /* If size is zero, free the memory */
    if (!size)
    {
        mm_free(ptr);

        return NULL;
    }

    /* Adjusted block size */
    size_t old_size = GET_SIZE(HDRP(ptr));
    /* Adjust block size to include overhead and alignment reqs */
    // for implicit free list
    // size_t new_asize = ALIGN(size + DSIZE);
    size_t new_asize = MAX(ALIGN(size + DSIZE), 3 * DSIZE);

    void* new_area_ptr = ptr;

    /* If new size is less than or equal to current block's size */
    if (new_asize <= old_size)
    {
        /* If difference between new_size and old_size is greater than minimum block size */
        place(ptr, new_asize);

        return ptr;
    }
    /* If new size is more than to current block's size */
    else
    {
        size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(ptr)));
        size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(ptr)));
        size_t prev_size = GET_SIZE(FTRP(PREV_BLKP(ptr)));
        size_t next_size = GET_SIZE(HDRP(NEXT_BLKP(ptr)));

        size_t temp_size = old_size;

        if (!next_alloc)
        {
            temp_size += next_size;
        }
        if (!prev_alloc)
        {
            temp_size += prev_size;

            new_area_ptr = PREV_BLKP(ptr);
        }

        if (temp_size >= new_asize)
        {            
            if (!next_alloc)
            {
                /* for explicit free list */
                remove_node(NEXT_BLKP(ptr));
            }

            if (new_area_ptr != ptr)
            {
                /* for explicit free list */
                remove_node(PREV_BLKP(ptr));

                memcpy(new_area_ptr, ptr, (old_size - DSIZE));
            }
            
            PUT(HDRP(new_area_ptr), PACK(temp_size, 1));
            PUT(FTRP(new_area_ptr), PACK(temp_size, 1));

            /* for next-fit. If next_ptr is pointing to the current block or the next block, it should be made to point to the previous block */
            // if ((next_ptr == ptr) || (next_ptr == NEXT_BLKP(ptr)))
            // {
            //     next_ptr = new_area_ptr;
            // }

            place(new_area_ptr, new_asize);

            return new_area_ptr;
        }
        /* If the current block is the last block of the heap, expand the heap by the required size */
        else if (!GET_SIZE(HDRP(NEXT_BLKP(ptr))))
        {
            temp_size = new_asize - old_size;

            if (((void*) - 1) == (new_area_ptr = mem_sbrk(temp_size)))
            {
                return NULL;
            }

            PUT(HDRP(ptr), PACK(new_asize, 1));
            PUT(FTRP(ptr), PACK(new_asize, 1));

            PUT(HDRP(NEXT_BLKP(ptr)), PACK(0, 1));

            return ptr;
        }
        else
        {
            if (NULL == (new_area_ptr = mm_malloc(size)))
            {
                return NULL;
            }
            
            memcpy(new_area_ptr, ptr, MIN(size, old_size - DSIZE));
            
            mm_free(ptr);
            
            return new_area_ptr;
        }
    }
}