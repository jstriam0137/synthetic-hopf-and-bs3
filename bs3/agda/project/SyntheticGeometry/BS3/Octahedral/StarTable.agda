{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.StarTable where

-- The original star-neighbour table.  Native paths certify every directed
-- incidence, and the cap tests refer to these literal numeric vertices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (Unit; tt; tt*)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
open import SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits using (finite-recursive)
open import SyntheticGeometry.BS3.Octahedral.PolygonTurns using (eq-fin-reflexive)
import SyntheticGeometry.VertexLinks as K
import SyntheticGeometry.Octahedral.FlagCoordinates as Coords
import SyntheticGeometry.Octahedral.SignedFlags as Signed

number : N.Vertex → FC.Fin 26
number N.V-v00 = FC.fzero
number N.V-v01 = (FC.fsuc FC.fzero)
number N.V-v10 = (FC.fsuc (FC.fsuc FC.fzero))
number N.V-v11 = (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))
number N.V-v20 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))
number N.V-v21 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))
number N.V-e000 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))
number N.V-e001 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))
number N.V-e010 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))
number N.V-e011 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))
number N.V-e100 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))
number N.V-e101 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))
number N.V-e110 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))
number N.V-e111 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))
number N.V-e200 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))
number N.V-e201 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))
number N.V-e210 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))
number N.V-e211 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))
number N.V-f000 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))
number N.V-f100 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))
number N.V-f010 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))
number N.V-f110 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))
number N.V-f001 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))))
number N.V-f101 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))))
number N.V-f011 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))))))
number N.V-f111 = (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))))))

unumber : FC.Fin 26 → N.Vertex
unumber FC.fzero = N.V-v00
unumber (FC.fsuc FC.fzero) = N.V-v01
unumber (FC.fsuc (FC.fsuc FC.fzero)) = N.V-v10
unumber (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))) = N.V-v11
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))) = N.V-v20
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))) = N.V-v21
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))) = N.V-e000
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))) = N.V-e001
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))) = N.V-e010
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))) = N.V-e011
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))) = N.V-e100
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))) = N.V-e101
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))) = N.V-e110
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))) = N.V-e111
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))) = N.V-e200
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))) = N.V-e201
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))) = N.V-e210
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))) = N.V-e211
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))) = N.V-f000
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))) = N.V-f100
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))) = N.V-f010
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))) = N.V-f110
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))) = N.V-f001
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))))) = N.V-f101
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))))) = N.V-f011
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))))))) = N.V-f111
unumber (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc ()))))))))))))))))))))))))))

number-section : (i : FC.Fin 26) → number (unumber i) ≡ i
number-section FC.fzero = refl
number-section (FC.fsuc FC.fzero) = refl
number-section (FC.fsuc (FC.fsuc FC.fzero)) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero)))))))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc FC.fzero))))))))))))))))))))))))) = refl
number-section (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc (FC.fsuc ()))))))))))))))))))))))))))

number-retraction : (v : N.Vertex) → unumber (number v) ≡ v
number-retraction N.V-v00 = refl
number-retraction N.V-v01 = refl
number-retraction N.V-v10 = refl
number-retraction N.V-v11 = refl
number-retraction N.V-v20 = refl
number-retraction N.V-v21 = refl
number-retraction N.V-e000 = refl
number-retraction N.V-e001 = refl
number-retraction N.V-e010 = refl
number-retraction N.V-e011 = refl
number-retraction N.V-e100 = refl
number-retraction N.V-e101 = refl
number-retraction N.V-e110 = refl
number-retraction N.V-e111 = refl
number-retraction N.V-e200 = refl
number-retraction N.V-e201 = refl
number-retraction N.V-e210 = refl
number-retraction N.V-e211 = refl
number-retraction N.V-f000 = refl
number-retraction N.V-f100 = refl
number-retraction N.V-f010 = refl
number-retraction N.V-f110 = refl
number-retraction N.V-f001 = refl
number-retraction N.V-f101 = refl
number-retraction N.V-f011 = refl
number-retraction N.V-f111 = refl

vertex-numbers : N.Vertex ≃ FC.Fin 26
vertex-numbers = isoToEquiv (iso number unumber number-section number-retraction)
vertices-finite : isFinSet N.Vertex
vertices-finite = EquivPresIsFinSet (invEquiv vertex-numbers) (finite-recursive 26)

vertex-decision : Discrete N.Vertex
vertex-decision v w = decide (FC.eq-fin 26 (number v) (number w)) refl
  where
  decide : (b : Bool) → FC.eq-fin 26 (number v) (number w) ≡ b → Dec (v ≡ w)
  decide true p = yes (invEq (congEquiv vertex-numbers) (FC.eq-fin-sound 26 _ _ p))
  decide false p = no λ q → false≢true (sym p
    ∙ cong (FC.eq-fin 26 (number v)) (sym (cong number q)) ∙ eq-fin-reflexive 26 (number v))

private
  lookup : (v w : N.Vertex) → K.incident N.presentation v w ⊎ Unit
  lookup N.V-v10 N.V-e000 = inl ((N.E-a0001 , true) , refl)
  lookup N.V-e000 N.V-v10 = inl ((N.E-a0001 , false) , refl)
  lookup N.V-v20 N.V-e000 = inl ((N.E-a0002 , true) , refl)
  lookup N.V-e000 N.V-v20 = inl ((N.E-a0002 , false) , refl)
  lookup N.V-v10 N.V-e001 = inl ((N.E-a0011 , true) , refl)
  lookup N.V-e001 N.V-v10 = inl ((N.E-a0011 , false) , refl)
  lookup N.V-v21 N.V-e001 = inl ((N.E-a0012 , true) , refl)
  lookup N.V-e001 N.V-v21 = inl ((N.E-a0012 , false) , refl)
  lookup N.V-v11 N.V-e010 = inl ((N.E-a0101 , true) , refl)
  lookup N.V-e010 N.V-v11 = inl ((N.E-a0101 , false) , refl)
  lookup N.V-v20 N.V-e010 = inl ((N.E-a0102 , true) , refl)
  lookup N.V-e010 N.V-v20 = inl ((N.E-a0102 , false) , refl)
  lookup N.V-v11 N.V-e011 = inl ((N.E-a0111 , true) , refl)
  lookup N.V-e011 N.V-v11 = inl ((N.E-a0111 , false) , refl)
  lookup N.V-v21 N.V-e011 = inl ((N.E-a0112 , true) , refl)
  lookup N.V-e011 N.V-v21 = inl ((N.E-a0112 , false) , refl)
  lookup N.V-v00 N.V-e100 = inl ((N.E-a1000 , true) , refl)
  lookup N.V-e100 N.V-v00 = inl ((N.E-a1000 , false) , refl)
  lookup N.V-v20 N.V-e100 = inl ((N.E-a1002 , true) , refl)
  lookup N.V-e100 N.V-v20 = inl ((N.E-a1002 , false) , refl)
  lookup N.V-v00 N.V-e101 = inl ((N.E-a1010 , true) , refl)
  lookup N.V-e101 N.V-v00 = inl ((N.E-a1010 , false) , refl)
  lookup N.V-v21 N.V-e101 = inl ((N.E-a1012 , true) , refl)
  lookup N.V-e101 N.V-v21 = inl ((N.E-a1012 , false) , refl)
  lookup N.V-v01 N.V-e110 = inl ((N.E-a1100 , true) , refl)
  lookup N.V-e110 N.V-v01 = inl ((N.E-a1100 , false) , refl)
  lookup N.V-v20 N.V-e110 = inl ((N.E-a1102 , true) , refl)
  lookup N.V-e110 N.V-v20 = inl ((N.E-a1102 , false) , refl)
  lookup N.V-v01 N.V-e111 = inl ((N.E-a1110 , true) , refl)
  lookup N.V-e111 N.V-v01 = inl ((N.E-a1110 , false) , refl)
  lookup N.V-v21 N.V-e111 = inl ((N.E-a1112 , true) , refl)
  lookup N.V-e111 N.V-v21 = inl ((N.E-a1112 , false) , refl)
  lookup N.V-v00 N.V-e200 = inl ((N.E-a2000 , true) , refl)
  lookup N.V-e200 N.V-v00 = inl ((N.E-a2000 , false) , refl)
  lookup N.V-v10 N.V-e200 = inl ((N.E-a2001 , true) , refl)
  lookup N.V-e200 N.V-v10 = inl ((N.E-a2001 , false) , refl)
  lookup N.V-v00 N.V-e201 = inl ((N.E-a2010 , true) , refl)
  lookup N.V-e201 N.V-v00 = inl ((N.E-a2010 , false) , refl)
  lookup N.V-v11 N.V-e201 = inl ((N.E-a2011 , true) , refl)
  lookup N.V-e201 N.V-v11 = inl ((N.E-a2011 , false) , refl)
  lookup N.V-v01 N.V-e210 = inl ((N.E-a2100 , true) , refl)
  lookup N.V-e210 N.V-v01 = inl ((N.E-a2100 , false) , refl)
  lookup N.V-v10 N.V-e210 = inl ((N.E-a2101 , true) , refl)
  lookup N.V-e210 N.V-v10 = inl ((N.E-a2101 , false) , refl)
  lookup N.V-v01 N.V-e211 = inl ((N.E-a2110 , true) , refl)
  lookup N.V-e211 N.V-v01 = inl ((N.E-a2110 , false) , refl)
  lookup N.V-v11 N.V-e211 = inl ((N.E-a2111 , true) , refl)
  lookup N.V-e211 N.V-v11 = inl ((N.E-a2111 , false) , refl)
  lookup N.V-e000 N.V-f000 = inl ((N.E-b0000 , true) , refl)
  lookup N.V-f000 N.V-e000 = inl ((N.E-b0000 , false) , refl)
  lookup N.V-v00 N.V-f000 = inl ((N.E-c0000 , true) , refl)
  lookup N.V-f000 N.V-v00 = inl ((N.E-c0000 , false) , refl)
  lookup N.V-e100 N.V-f000 = inl ((N.E-b0001 , true) , refl)
  lookup N.V-f000 N.V-e100 = inl ((N.E-b0001 , false) , refl)
  lookup N.V-v10 N.V-f000 = inl ((N.E-c0001 , true) , refl)
  lookup N.V-f000 N.V-v10 = inl ((N.E-c0001 , false) , refl)
  lookup N.V-e200 N.V-f000 = inl ((N.E-b0002 , true) , refl)
  lookup N.V-f000 N.V-e200 = inl ((N.E-b0002 , false) , refl)
  lookup N.V-v20 N.V-f000 = inl ((N.E-c0002 , true) , refl)
  lookup N.V-f000 N.V-v20 = inl ((N.E-c0002 , false) , refl)
  lookup N.V-e000 N.V-f100 = inl ((N.E-b1000 , true) , refl)
  lookup N.V-f100 N.V-e000 = inl ((N.E-b1000 , false) , refl)
  lookup N.V-v01 N.V-f100 = inl ((N.E-c1000 , true) , refl)
  lookup N.V-f100 N.V-v01 = inl ((N.E-c1000 , false) , refl)
  lookup N.V-e110 N.V-f100 = inl ((N.E-b1001 , true) , refl)
  lookup N.V-f100 N.V-e110 = inl ((N.E-b1001 , false) , refl)
  lookup N.V-v10 N.V-f100 = inl ((N.E-c1001 , true) , refl)
  lookup N.V-f100 N.V-v10 = inl ((N.E-c1001 , false) , refl)
  lookup N.V-e210 N.V-f100 = inl ((N.E-b1002 , true) , refl)
  lookup N.V-f100 N.V-e210 = inl ((N.E-b1002 , false) , refl)
  lookup N.V-v20 N.V-f100 = inl ((N.E-c1002 , true) , refl)
  lookup N.V-f100 N.V-v20 = inl ((N.E-c1002 , false) , refl)
  lookup N.V-e010 N.V-f010 = inl ((N.E-b0100 , true) , refl)
  lookup N.V-f010 N.V-e010 = inl ((N.E-b0100 , false) , refl)
  lookup N.V-v00 N.V-f010 = inl ((N.E-c0100 , true) , refl)
  lookup N.V-f010 N.V-v00 = inl ((N.E-c0100 , false) , refl)
  lookup N.V-e100 N.V-f010 = inl ((N.E-b0101 , true) , refl)
  lookup N.V-f010 N.V-e100 = inl ((N.E-b0101 , false) , refl)
  lookup N.V-v11 N.V-f010 = inl ((N.E-c0101 , true) , refl)
  lookup N.V-f010 N.V-v11 = inl ((N.E-c0101 , false) , refl)
  lookup N.V-e201 N.V-f010 = inl ((N.E-b0102 , true) , refl)
  lookup N.V-f010 N.V-e201 = inl ((N.E-b0102 , false) , refl)
  lookup N.V-v20 N.V-f010 = inl ((N.E-c0102 , true) , refl)
  lookup N.V-f010 N.V-v20 = inl ((N.E-c0102 , false) , refl)
  lookup N.V-e010 N.V-f110 = inl ((N.E-b1100 , true) , refl)
  lookup N.V-f110 N.V-e010 = inl ((N.E-b1100 , false) , refl)
  lookup N.V-v01 N.V-f110 = inl ((N.E-c1100 , true) , refl)
  lookup N.V-f110 N.V-v01 = inl ((N.E-c1100 , false) , refl)
  lookup N.V-e110 N.V-f110 = inl ((N.E-b1101 , true) , refl)
  lookup N.V-f110 N.V-e110 = inl ((N.E-b1101 , false) , refl)
  lookup N.V-v11 N.V-f110 = inl ((N.E-c1101 , true) , refl)
  lookup N.V-f110 N.V-v11 = inl ((N.E-c1101 , false) , refl)
  lookup N.V-e211 N.V-f110 = inl ((N.E-b1102 , true) , refl)
  lookup N.V-f110 N.V-e211 = inl ((N.E-b1102 , false) , refl)
  lookup N.V-v20 N.V-f110 = inl ((N.E-c1102 , true) , refl)
  lookup N.V-f110 N.V-v20 = inl ((N.E-c1102 , false) , refl)
  lookup N.V-e001 N.V-f001 = inl ((N.E-b0010 , true) , refl)
  lookup N.V-f001 N.V-e001 = inl ((N.E-b0010 , false) , refl)
  lookup N.V-v00 N.V-f001 = inl ((N.E-c0010 , true) , refl)
  lookup N.V-f001 N.V-v00 = inl ((N.E-c0010 , false) , refl)
  lookup N.V-e101 N.V-f001 = inl ((N.E-b0011 , true) , refl)
  lookup N.V-f001 N.V-e101 = inl ((N.E-b0011 , false) , refl)
  lookup N.V-v10 N.V-f001 = inl ((N.E-c0011 , true) , refl)
  lookup N.V-f001 N.V-v10 = inl ((N.E-c0011 , false) , refl)
  lookup N.V-e200 N.V-f001 = inl ((N.E-b0012 , true) , refl)
  lookup N.V-f001 N.V-e200 = inl ((N.E-b0012 , false) , refl)
  lookup N.V-v21 N.V-f001 = inl ((N.E-c0012 , true) , refl)
  lookup N.V-f001 N.V-v21 = inl ((N.E-c0012 , false) , refl)
  lookup N.V-e001 N.V-f101 = inl ((N.E-b1010 , true) , refl)
  lookup N.V-f101 N.V-e001 = inl ((N.E-b1010 , false) , refl)
  lookup N.V-v01 N.V-f101 = inl ((N.E-c1010 , true) , refl)
  lookup N.V-f101 N.V-v01 = inl ((N.E-c1010 , false) , refl)
  lookup N.V-e111 N.V-f101 = inl ((N.E-b1011 , true) , refl)
  lookup N.V-f101 N.V-e111 = inl ((N.E-b1011 , false) , refl)
  lookup N.V-v10 N.V-f101 = inl ((N.E-c1011 , true) , refl)
  lookup N.V-f101 N.V-v10 = inl ((N.E-c1011 , false) , refl)
  lookup N.V-e210 N.V-f101 = inl ((N.E-b1012 , true) , refl)
  lookup N.V-f101 N.V-e210 = inl ((N.E-b1012 , false) , refl)
  lookup N.V-v21 N.V-f101 = inl ((N.E-c1012 , true) , refl)
  lookup N.V-f101 N.V-v21 = inl ((N.E-c1012 , false) , refl)
  lookup N.V-e011 N.V-f011 = inl ((N.E-b0110 , true) , refl)
  lookup N.V-f011 N.V-e011 = inl ((N.E-b0110 , false) , refl)
  lookup N.V-v00 N.V-f011 = inl ((N.E-c0110 , true) , refl)
  lookup N.V-f011 N.V-v00 = inl ((N.E-c0110 , false) , refl)
  lookup N.V-e101 N.V-f011 = inl ((N.E-b0111 , true) , refl)
  lookup N.V-f011 N.V-e101 = inl ((N.E-b0111 , false) , refl)
  lookup N.V-v11 N.V-f011 = inl ((N.E-c0111 , true) , refl)
  lookup N.V-f011 N.V-v11 = inl ((N.E-c0111 , false) , refl)
  lookup N.V-e201 N.V-f011 = inl ((N.E-b0112 , true) , refl)
  lookup N.V-f011 N.V-e201 = inl ((N.E-b0112 , false) , refl)
  lookup N.V-v21 N.V-f011 = inl ((N.E-c0112 , true) , refl)
  lookup N.V-f011 N.V-v21 = inl ((N.E-c0112 , false) , refl)
  lookup N.V-e011 N.V-f111 = inl ((N.E-b1110 , true) , refl)
  lookup N.V-f111 N.V-e011 = inl ((N.E-b1110 , false) , refl)
  lookup N.V-v01 N.V-f111 = inl ((N.E-c1110 , true) , refl)
  lookup N.V-f111 N.V-v01 = inl ((N.E-c1110 , false) , refl)
  lookup N.V-e111 N.V-f111 = inl ((N.E-b1111 , true) , refl)
  lookup N.V-f111 N.V-e111 = inl ((N.E-b1111 , false) , refl)
  lookup N.V-v11 N.V-f111 = inl ((N.E-c1111 , true) , refl)
  lookup N.V-f111 N.V-v11 = inl ((N.E-c1111 , false) , refl)
  lookup N.V-e211 N.V-f111 = inl ((N.E-b1112 , true) , refl)
  lookup N.V-f111 N.V-e211 = inl ((N.E-b1112 , false) , refl)
  lookup N.V-v21 N.V-f111 = inl ((N.E-c1112 , true) , refl)
  lookup N.V-f111 N.V-v21 = inl ((N.E-c1112 , false) , refl)
  lookup _ _ = inr tt

seek : N.Vertex → N.Vertex → (N.Edge × Bool) ⊎ Unit
seek v w = Sum.map fst (λ x → x) (lookup v w)

seek-actual : (z : N.Edge × Bool) → seek (K.ends N.presentation z .fst) (K.ends N.presentation z .snd) ≡ inl z
seek-actual (N.E-a0001 , true) = refl
seek-actual (N.E-a0001 , false) = refl
seek-actual (N.E-a0002 , true) = refl
seek-actual (N.E-a0002 , false) = refl
seek-actual (N.E-a0011 , true) = refl
seek-actual (N.E-a0011 , false) = refl
seek-actual (N.E-a0012 , true) = refl
seek-actual (N.E-a0012 , false) = refl
seek-actual (N.E-a0101 , true) = refl
seek-actual (N.E-a0101 , false) = refl
seek-actual (N.E-a0102 , true) = refl
seek-actual (N.E-a0102 , false) = refl
seek-actual (N.E-a0111 , true) = refl
seek-actual (N.E-a0111 , false) = refl
seek-actual (N.E-a0112 , true) = refl
seek-actual (N.E-a0112 , false) = refl
seek-actual (N.E-a1000 , true) = refl
seek-actual (N.E-a1000 , false) = refl
seek-actual (N.E-a1002 , true) = refl
seek-actual (N.E-a1002 , false) = refl
seek-actual (N.E-a1010 , true) = refl
seek-actual (N.E-a1010 , false) = refl
seek-actual (N.E-a1012 , true) = refl
seek-actual (N.E-a1012 , false) = refl
seek-actual (N.E-a1100 , true) = refl
seek-actual (N.E-a1100 , false) = refl
seek-actual (N.E-a1102 , true) = refl
seek-actual (N.E-a1102 , false) = refl
seek-actual (N.E-a1110 , true) = refl
seek-actual (N.E-a1110 , false) = refl
seek-actual (N.E-a1112 , true) = refl
seek-actual (N.E-a1112 , false) = refl
seek-actual (N.E-a2000 , true) = refl
seek-actual (N.E-a2000 , false) = refl
seek-actual (N.E-a2001 , true) = refl
seek-actual (N.E-a2001 , false) = refl
seek-actual (N.E-a2010 , true) = refl
seek-actual (N.E-a2010 , false) = refl
seek-actual (N.E-a2011 , true) = refl
seek-actual (N.E-a2011 , false) = refl
seek-actual (N.E-a2100 , true) = refl
seek-actual (N.E-a2100 , false) = refl
seek-actual (N.E-a2101 , true) = refl
seek-actual (N.E-a2101 , false) = refl
seek-actual (N.E-a2110 , true) = refl
seek-actual (N.E-a2110 , false) = refl
seek-actual (N.E-a2111 , true) = refl
seek-actual (N.E-a2111 , false) = refl
seek-actual (N.E-b0000 , true) = refl
seek-actual (N.E-b0000 , false) = refl
seek-actual (N.E-c0000 , true) = refl
seek-actual (N.E-c0000 , false) = refl
seek-actual (N.E-b0001 , true) = refl
seek-actual (N.E-b0001 , false) = refl
seek-actual (N.E-c0001 , true) = refl
seek-actual (N.E-c0001 , false) = refl
seek-actual (N.E-b0002 , true) = refl
seek-actual (N.E-b0002 , false) = refl
seek-actual (N.E-c0002 , true) = refl
seek-actual (N.E-c0002 , false) = refl
seek-actual (N.E-b1000 , true) = refl
seek-actual (N.E-b1000 , false) = refl
seek-actual (N.E-c1000 , true) = refl
seek-actual (N.E-c1000 , false) = refl
seek-actual (N.E-b1001 , true) = refl
seek-actual (N.E-b1001 , false) = refl
seek-actual (N.E-c1001 , true) = refl
seek-actual (N.E-c1001 , false) = refl
seek-actual (N.E-b1002 , true) = refl
seek-actual (N.E-b1002 , false) = refl
seek-actual (N.E-c1002 , true) = refl
seek-actual (N.E-c1002 , false) = refl
seek-actual (N.E-b0100 , true) = refl
seek-actual (N.E-b0100 , false) = refl
seek-actual (N.E-c0100 , true) = refl
seek-actual (N.E-c0100 , false) = refl
seek-actual (N.E-b0101 , true) = refl
seek-actual (N.E-b0101 , false) = refl
seek-actual (N.E-c0101 , true) = refl
seek-actual (N.E-c0101 , false) = refl
seek-actual (N.E-b0102 , true) = refl
seek-actual (N.E-b0102 , false) = refl
seek-actual (N.E-c0102 , true) = refl
seek-actual (N.E-c0102 , false) = refl
seek-actual (N.E-b1100 , true) = refl
seek-actual (N.E-b1100 , false) = refl
seek-actual (N.E-c1100 , true) = refl
seek-actual (N.E-c1100 , false) = refl
seek-actual (N.E-b1101 , true) = refl
seek-actual (N.E-b1101 , false) = refl
seek-actual (N.E-c1101 , true) = refl
seek-actual (N.E-c1101 , false) = refl
seek-actual (N.E-b1102 , true) = refl
seek-actual (N.E-b1102 , false) = refl
seek-actual (N.E-c1102 , true) = refl
seek-actual (N.E-c1102 , false) = refl
seek-actual (N.E-b0010 , true) = refl
seek-actual (N.E-b0010 , false) = refl
seek-actual (N.E-c0010 , true) = refl
seek-actual (N.E-c0010 , false) = refl
seek-actual (N.E-b0011 , true) = refl
seek-actual (N.E-b0011 , false) = refl
seek-actual (N.E-c0011 , true) = refl
seek-actual (N.E-c0011 , false) = refl
seek-actual (N.E-b0012 , true) = refl
seek-actual (N.E-b0012 , false) = refl
seek-actual (N.E-c0012 , true) = refl
seek-actual (N.E-c0012 , false) = refl
seek-actual (N.E-b1010 , true) = refl
seek-actual (N.E-b1010 , false) = refl
seek-actual (N.E-c1010 , true) = refl
seek-actual (N.E-c1010 , false) = refl
seek-actual (N.E-b1011 , true) = refl
seek-actual (N.E-b1011 , false) = refl
seek-actual (N.E-c1011 , true) = refl
seek-actual (N.E-c1011 , false) = refl
seek-actual (N.E-b1012 , true) = refl
seek-actual (N.E-b1012 , false) = refl
seek-actual (N.E-c1012 , true) = refl
seek-actual (N.E-c1012 , false) = refl
seek-actual (N.E-b0110 , true) = refl
seek-actual (N.E-b0110 , false) = refl
seek-actual (N.E-c0110 , true) = refl
seek-actual (N.E-c0110 , false) = refl
seek-actual (N.E-b0111 , true) = refl
seek-actual (N.E-b0111 , false) = refl
seek-actual (N.E-c0111 , true) = refl
seek-actual (N.E-c0111 , false) = refl
seek-actual (N.E-b0112 , true) = refl
seek-actual (N.E-b0112 , false) = refl
seek-actual (N.E-c0112 , true) = refl
seek-actual (N.E-c0112 , false) = refl
seek-actual (N.E-b1110 , true) = refl
seek-actual (N.E-b1110 , false) = refl
seek-actual (N.E-c1110 , true) = refl
seek-actual (N.E-c1110 , false) = refl
seek-actual (N.E-b1111 , true) = refl
seek-actual (N.E-b1111 , false) = refl
seek-actual (N.E-c1111 , true) = refl
seek-actual (N.E-c1111 , false) = refl
seek-actual (N.E-b1112 , true) = refl
seek-actual (N.E-b1112 , false) = refl
seek-actual (N.E-c1112 , true) = refl
seek-actual (N.E-c1112 , false) = refl

seek-diagonal : (v : N.Vertex) → seek v v ≡ inr tt
seek-diagonal N.V-v00 = refl
seek-diagonal N.V-v01 = refl
seek-diagonal N.V-v10 = refl
seek-diagonal N.V-v11 = refl
seek-diagonal N.V-v20 = refl
seek-diagonal N.V-v21 = refl
seek-diagonal N.V-e000 = refl
seek-diagonal N.V-e001 = refl
seek-diagonal N.V-e010 = refl
seek-diagonal N.V-e011 = refl
seek-diagonal N.V-e100 = refl
seek-diagonal N.V-e101 = refl
seek-diagonal N.V-e110 = refl
seek-diagonal N.V-e111 = refl
seek-diagonal N.V-e200 = refl
seek-diagonal N.V-e201 = refl
seek-diagonal N.V-e210 = refl
seek-diagonal N.V-e211 = refl
seek-diagonal N.V-f000 = refl
seek-diagonal N.V-f100 = refl
seek-diagonal N.V-f010 = refl
seek-diagonal N.V-f110 = refl
seek-diagonal N.V-f001 = refl
seek-diagonal N.V-f101 = refl
seek-diagonal N.V-f011 = refl
seek-diagonal N.V-f111 = refl

in-option : {A : Type} (x y : A) → Path (A ⊎ Unit) (inl x) (inl y) → x ≡ y
in-option x y = cong (λ { (inl a) → a ; (inr _) → x })

seeks : (v w : N.Vertex) (h : K.incident N.presentation v w) → seek v w ≡ inl (h .fst)
seeks v w (z , p) = sym (cong (λ u → seek (u .fst) (u .snd)) p) ∙ seek-actual z

graph-simple : K.simple N.presentation
graph-simple v w (a , p) (b , q) = Σ≡Prop (λ _ → isSet× N.set-vertices N.set-vertices _ _)
  (in-option a b (sym (seek-actual a)
    ∙ cong (λ z → seek (z .fst) (z .snd)) (p ∙ sym q) ∙ seek-actual b))

graph-loopless : K.loopless N.presentation
graph-loopless v h = Sum.⊎Path.inl≢inr (h .fst) tt (sym (seeks v v h) ∙ seek-diagonal v)

seek-witness : (v w : N.Vertex) (z : N.Edge × Bool) → seek v w ≡ inl z → K.ends N.presentation z ≡ (v , w)
seek-witness v w z eq = recover (lookup v w) eq
  where
  recover : (hit : K.incident N.presentation v w ⊎ Unit)
    → Sum.map fst (λ x → x) hit ≡ inl z → K.ends N.presentation z ≡ (v , w)
  recover (inl (e , p)) q = cong (K.ends N.presentation) (sym (in-option e z q)) ∙ p
  recover (inr tt) q = Empty.rec (Sum.⊎Path.inl≢inr z tt (sym q))

incident-decision : (v w : N.Vertex) → Dec (K.incident N.presentation v w)
incident-decision v w = decide (seek v w) refl
  where
  decide : (u : (N.Edge × Bool) ⊎ Unit) → seek v w ≡ u → Dec (K.incident N.presentation v w)
  decide (inl z) p = yes (z , seek-witness v w z p)
  decide (inr tt) p = no λ h → Sum.⊎Path.inl≢inr (h .fst) tt (sym (seeks v w h) ∙ p)

module Labels (v : N.Vertex) = K.Classify N.presentation v vertex-decision (incident-decision v) graph-loopless
label = Labels.label
code = Labels.code

-- Every maximal flag has one vertex of each rank. An edge always changes
-- rank, so a fixed vertex cannot be a neighbour of the whole triangle.
private
  module FlagRanks (I : Type) (L : I → Type) where
    module F = Coords.Signed I L
    private
      V = P.Presentation.Vertex F.presentation

      same-rank : V → V → Bool
      same-rank (inl _) (inl _) = true
      same-rank (inr (inl _)) (inr (inl _)) = true
      same-rank (inr (inr _)) (inr (inr _)) = true
      same-rank _ _ = false

      changes-rank : (z : F.Edges × Bool) → let p = K.ends F.presentation z in
        same-rank (p .fst) (p .snd) ≡ false
      changes-rank (inl _ , true) = refl
      changes-rank (inl _ , false) = refl
      changes-rank (inr (inl _) , true) = refl
      changes-rank (inr (inl _) , false) = refl
      changes-rank (inr (inr _) , true) = refl
      changes-rank (inr (inr _) , false) = refl

      different : (v w : V) → K.incident F.presentation v w → same-rank v w ≡ false
      different v w (z , p) = sym (cong (λ x → same-rank (fst x) (snd x)) p) ∙ changes-rank z

    omitted : K.no-common-neighbour F.presentation
    omitted (inl v) t a b c = false≢true (sym (different (inl v) _ a))
    omitted (inr (inl v)) t a b c = false≢true (sym (different (inr (inl v)) _ b))
    omitted (inr (inr v)) t a b c = false≢true (sym (different (inr (inr v)) _ c))

  abstract
    omitted : K.no-common-neighbour N.presentation
    omitted = subst K.no-common-neighbour (sym (N.numeric-presentation-path ∙ Coords.coordinate-presentation-path))
      (FlagRanks.omitted Signed.Axis (λ _ → Bool))

edge-ok : (v : N.Vertex) → K.edge-fit N.presentation (label v)
edge-ok v = K.coded-edges-fit N.presentation v (label v) (code v)

face-ok : (v : N.Vertex) → K.face-fit N.presentation (label v)
face-ok v = K.coded-faces-fit N.presentation v (label v) (code v) omitted
