# Initial counts of rooted trees with equally large nonroot levels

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Robert P. P. McKone on rooted trees with equally large nonroot levels

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A393/A393518.seq

Paper 6b2eedbd261a73f3bc59dd39 / 7 / root

SHA-256: c20925cc63405aa7e1f747eb13281b2722d0129ade16415d501299baf4fd261c

Robert P. P. McKone, OEIS A393518, revision twenty nine, lines two through six, initial data, name and meaning of level size.

%S A393518 1,1,2,2,4,2,9,2,15,14,25,2,142,2,81,388,621,2,1924,2,9827,7005,1082,
%T A393518 2,130832,116410,4199,138842,1060297,2,6948453,2,11681711,2930199,
%U A393518 65835,174457247,367905261,2,262636,63984770,6498849836,2,32719442737,2,17664340990
%N A393518 Number of unlabeled rooted trees with n nodes whose level sizes are equal, excluding the root level.
%C A393518 Level size is the number of nodes (terminal or nonterminal) at a given distance from the root.
