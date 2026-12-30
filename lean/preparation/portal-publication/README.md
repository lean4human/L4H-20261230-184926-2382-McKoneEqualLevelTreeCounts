# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Initial counts of rooted trees with equally large nonroot levels

## Original statement

    For $n\ge1$, let $a(n)$ count rooted trees on $n$ vertices up to isomorphism preserving the root. Count a tree only if all its nonempty levels at positive distances from the root have equal size. The size of level $i$ counts every vertex at distance $i$, including leaves.
    
    In order from $n=1$ to $n=45$, the values of $a(n)$ are
    
    $1, 1, 2, 2, 4, 2, 9, 2, 15$  
    $14, 25, 2, 142, 2, 81, 388$  
    $621, 2, 1924, 2, 9827, 7005$  
    $1082, 2, 130832, 116410, 4199$  
    $138842, 1060297, 2, 6948453$  
    $2, 11681711, 2930199$  
    $65835, 174457247, 367905261$  
    $2, 262636, 63984770$  
    $6498849836, 2$  
    $32719442737, 2, 17664340990$

## Source or original work

    Robert P. P. McKone contributed the initial counts and extended the data in revision seventeen. He also provided lists of trees through nineteen vertices.

## Definitions and assumptions

    Trees are finite simple undirected trees with no order on the children. Distance counts edges. Level zero consists of the root and is omitted from the comparison. With fewer than two occupied positive levels the condition holds automatically.
