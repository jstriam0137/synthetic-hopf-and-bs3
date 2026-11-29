{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Selected059Client where

import SyntheticGeometry.BS3.Selected.Closed as C

selected-product : C.Product
selected-product = C.product

selected-projection : C.ProjectedProduct
selected-projection = C.projected-product

attaching-null : C.Null
attaching-null = C.attaching-null

chosen-multiplication : C.Agreement
chosen-multiplication = C.multiplication-agrees
