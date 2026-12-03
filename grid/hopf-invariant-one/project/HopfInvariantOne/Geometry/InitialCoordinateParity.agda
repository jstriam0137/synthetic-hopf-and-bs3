{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.InitialCoordinateParity where

-- Normalize the first sphere observation on the entire bottom homotopy
-- group in the pointed-sphere model, with its positive integer generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (⌣ₖ-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw↦1; HⁿSⁿ-raw≃G; HⁿSⁿ-raw≃G-inv; HⁿSⁿ-raw≃G-inv-isInv)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff
import HopfInvariantOne.Geometry.SphereInitialEMStage as Init

open PlusBis

parity : GroupHom ℤGroup (ℤGroup/ 2)
parity = ℤ→Fin 1 , isHomℤ→Fin 1

from-one : (h : GroupHom ℤGroup (ℤGroup/ 2)) → h .fst (pos 1) ≡ fone → (z : ℤ) → h .fst z ≡ parity .fst z
from-one h p z = cong (h .fst) (sym (rUnitℤ·ℤ z)) ∙ homPresℤ· h (pos 1) z
  ∙ cong (z ℤ[ ℤGroup/ 2 ]·_) p ∙ sym (homPresℤ· parity (pos 1) z) ∙ cong (parity .fst) (rUnitℤ·ℤ z)

module Sphere (k : ℕ) where
  N = 2 + k
  X = S₊∙ N
  E = EM∙ ℤ/2 N
  module I = Init.Initial (suc k)
  degree = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ (suc k))
  coefficient = compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (suc k) E)) (Coeff.Coefficients.EM-homotopy-equivalence ℤ/2 k)
  observation = π'∘∙Hom (suc k) I.fundamental
  identity = ST.∣ idfun∙ X ∣₂
  private
    code = HⁿSⁿ-raw≃G ℤ/2 N .fst
    raw-zero : HⁿSⁿ-raw≃G-inv ℤ/2Ring N fzero ≡ const∙ X E
    raw-zero = →∙Homogeneous≡ (isHomogeneousEM N) (funExt λ x →
      cong (subst (EM ℤ/2) (+'-comm N 0)) (⌣ₖ-0ₖ {G'' = ℤ/2Ring} N 0 (I.fundamental .fst x))
      ∙ subst-EM-0ₖ (+'-comm N 0))
    code-zero = sym (cong code raw-zero) ∙ HⁿSⁿ-raw≃G-inv-isInv ℤ/2Ring N fzero
    decode = ST.rec (AbGroupStr.is-set (ℤ/2 .snd)) code

  fundamental-nonzero : ¬ (ST.∣ I.fundamental ∣₂ ≡ 0ₕ∙ N)
  fundamental-nonzero p = snotz (cong fst (sym (gen-HⁿSⁿ-raw↦1 ℤ/2Ring N) ∙ cong decode p ∙ code-zero))

  private
    v = observation .fst identity
    module H = GroupStr (π'Gr (suc k) E .snd)
    nonzero : ¬ (coefficient .fst .fst v ≡ fzero)
    nonzero p = fundamental-nonzero (sym (cong ST.∣_∣₂ (∘∙-idˡ I.fundamental))
      ∙ isoFunInjective (equivToIso (coefficient .fst)) v H.1g (p ∙ sym (IsGroupHom.pres1 (coefficient .snd))))
    nonzero→one : (z : Fin 2) → ¬ (z ≡ fzero) → z ≡ fone
    nonzero→one = ℤ/2-elim (λ contra → Empty.rec (contra refl)) (λ _ → refl)

  identity-observation : coefficient .fst .fst v ≡ fone
  identity-observation = nonzero→one _ nonzero

  normalized : GroupHom ℤGroup (ℤGroup/ 2)
  normalized = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv degree))
    (compGroupHom observation (GroupEquiv→GroupHom coefficient))

  normalized-one : normalized .fst (pos 1) ≡ fone
  normalized-one = cong (λ v → coefficient .fst .fst (observation .fst v))
    (cong (invEq (degree .fst)) (sym (πₙ'Sⁿ≅ℤ-idfun∙ (suc k))) ∙ retEq (degree .fst) identity)
    ∙ identity-observation

  normalized-is-parity : normalized ≡ parity
  normalized-is-parity = GroupHom≡ (funExt (from-one normalized normalized-one))

  formula : (x : π'Gr (suc k) X .fst) → coefficient .fst .fst (observation .fst x) ≡ parity .fst (degree .fst .fst x)
  formula x = sym (cong (λ v → coefficient .fst .fst (observation .fst v)) (retEq (degree .fst) x))
    ∙ funExt⁻ (cong fst normalized-is-parity) (degree .fst .fst x)
