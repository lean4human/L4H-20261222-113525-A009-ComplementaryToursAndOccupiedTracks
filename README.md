# Complementary tours and occupied tracks

## Original statement

Let the site graph have $t\ge 2$ sites and $2t$ labelled tracks from the two colored tours, with total weight $2c$ and $t<c$. Assign each track its integer weight, and call a track occupied when its path has an internal vertex. Assume every tour has weight at most $c$ and each unoccupied track has weight at most one. If the edge complement of a tour is also a tour, both have weight $c$. No tour contains every occupied track.

## Source or original work

Xingzhi Zhan, Intersection of a longest path and a longest cycle in a k-connected graph, arXiv preprint 2612.14683, version 1, December 2026. Section 2, page 3, paragraph defining tours and occupied tracks.

## Definitions and assumptions

A tour is a Hamilton cycle of the labelled site multigraph. With two sites it uses two distinct parallel edges. Parallel edges are counted separately.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Intersection of a longest path and a longest cycle in a k-connected graph

https://arxiv.org/pdf/2612.14683v1

File SHA-256: 5fe28b8577a7fba52a5ae5070ace55afef3a0cd71cd6857eb61c60e9961b62af

Section 2, page 3, paragraph defining tours and occupied tracks

Hence each has weight exactly $c$. Call a track occupied if it has an interior vertex. No tour covers all occupied tracks.
