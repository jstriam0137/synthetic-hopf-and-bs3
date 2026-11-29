{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Octahedral.ChamberCoverCounts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.SumFin using (Fin; SumFin≃Fin)
open import Cubical.Functions.Fibration using (fiberEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates using (Triangles)

Both : C.Base → Type₀
Both T = C.Axes T × O.Diagonals T
Blank : C.Base → Type₀
Blank _ = Unit
Faces : (C.Base → Type₀) → Type₁
Faces M = Σ[ j ∈ Σ C.Base M ] Triangles (fst j)
axis : Faces Both → Faces C.Axes
axis ((T , a , d) , c) = (T , a) , c
diagonal : Faces Both → Faces O.Diagonals
diagonal ((T , a , d) , c) = (T , d) , c
forget : (M : C.Base → Type₀) → Faces M → Faces Blank
forget M ((T , m) , c) = (T , tt) , c

axis-nesting : Iso (Faces Both) (Σ[ r ∈ Faces C.Axes ] O.Diagonals (fst (fst r)))
Iso.fun axis-nesting ((T , a , d) , c) = ((T , a) , c) , d
Iso.inv axis-nesting (((T , a) , c) , d) = (T , a , d) , c
Iso.sec axis-nesting _ = refl
Iso.ret axis-nesting _ = refl
diagonal-nesting : Iso (Faces Both) (Σ[ r ∈ Faces O.Diagonals ] C.Axes (fst (fst r)))
Iso.fun diagonal-nesting ((T , a , d) , c) = ((T , d) , c) , a
Iso.inv diagonal-nesting (((T , d) , c) , a) = (T , a , d) , c
Iso.sec diagonal-nesting _ = refl
Iso.ret diagonal-nesting _ = refl
blank-nesting : (M : C.Base → Type₀) → Iso (Faces M) (Σ[ r ∈ Faces Blank ] M (fst (fst r)))
Iso.fun (blank-nesting M) ((T , m) , c) = ((T , tt) , c) , m
Iso.inv (blank-nesting M) (((T , tt) , c) , m) = (T , m) , c
Iso.sec (blank-nesting M) (((T , tt) , c) , m) = refl
Iso.ret (blank-nesting M) _ = refl

axis-fiber : (r : Faces C.Axes) → fiber axis r ≃ O.Diagonals (fst (fst r))
axis-fiber r = compEquiv (Σ-cong-equiv-fst (isoToEquiv axis-nesting))
  (fiberEquiv (λ r → O.Diagonals (fst (fst r))) r)
diagonal-fiber : (r : Faces O.Diagonals) → fiber diagonal r ≃ C.Axes (fst (fst r))
diagonal-fiber r = compEquiv (Σ-cong-equiv-fst (isoToEquiv diagonal-nesting))
  (fiberEquiv (λ r → C.Axes (fst (fst r))) r)
blank-fiber : (M : C.Base → Type₀) (r : Faces Blank) → fiber (forget M) r ≃ M (fst (fst r))
blank-fiber M r = compEquiv (Σ-cong-equiv-fst (isoToEquiv (blank-nesting M)))
  (fiberEquiv (λ r → M (fst (fst r))) r)

axis-four : (r : Faces C.Axes) → PT.∥ Fin 4 ≃ fiber axis r ∥₁
axis-four r = PT.map (λ e → invEquiv (compEquiv (axis-fiber r)
  (compEquiv e (compEquiv O.diagonal-order (invEquiv (SumFin≃Fin 4))))))
  (O.diagonals-locally (fst (fst r)))
diagonal-three : (r : Faces O.Diagonals) → PT.∥ Fin 3 ≃ fiber diagonal r ∥₁
diagonal-three r = PT.map (λ e → invEquiv (compEquiv (diagonal-fiber r)
  (compEquiv e (compEquiv (FC.ordinal-equiv 3) (invEquiv (SumFin≃Fin 3))))))
  (C.axes-locally (fst (fst r)))
from-axis-three : (r : Faces Blank) → PT.∥ Fin 3 ≃ fiber (forget C.Axes) r ∥₁
from-axis-three r = PT.map (λ e → invEquiv (compEquiv (blank-fiber C.Axes r)
  (compEquiv e (compEquiv (FC.ordinal-equiv 3) (invEquiv (SumFin≃Fin 3))))))
  (C.axes-locally (fst (fst r)))
from-diagonal-four : (r : Faces Blank) → PT.∥ Fin 4 ≃ fiber (forget O.Diagonals) r ∥₁
from-diagonal-four r = PT.map (λ e → invEquiv (compEquiv (blank-fiber O.Diagonals r)
  (compEquiv e (compEquiv O.diagonal-order (invEquiv (SumFin≃Fin 4))))))
  (O.diagonals-locally (fst (fst r)))
