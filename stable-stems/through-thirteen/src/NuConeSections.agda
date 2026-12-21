{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeSections where

-- A section for every choice of Moore extension and nullhomotopy.
-- The map on the ninth stem represented by the Moore extension is
-- an equivalence even before the eight additional suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import MooreEta using (M; H; module C; computes-on)
open import MooreEtaIso using (equivalence)
open import NuConeExact using (Nine; Cone; top; q)
open import NuConeLift using (Choice; suspend; natural; map; possible; project)
open import SuspendedClasses using (S; up∙)
open ST using (∣_∣₂)

axes : GroupEquiv H Nine
axes = compGroupEquiv equivalence (Stem.stabilize 9 8)

entry : Choice → GroupHom H Cone
entry c = compGroupHom (suspend M 19 8) (π'∘∙Hom 27 (map c))

section : Choice → GroupHom Nine Cone
section c = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv axes)) (entry c)

private
  opaque
    triangle : (c : Choice) (v : fst (π'Gr 27 (S 8 M))) →
      fst top (fst (π'∘∙Hom 27 (map c)) v) ≡
      fst (π'∘∙Hom 27 (up∙ 8 (C.extension (fst c)))) v
    triangle c = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (sym (∘∙-assoc q (map c) g) ∙ cong (_∘∙ g) (project c))

opaque
  project-entry : (c : Choice) (v : fst H) → fst top (fst (entry c) v) ≡ fst (fst axes) v
  project-entry c v = triangle c (fst (suspend M 19 8) v)
    ∙ sym (natural 19 (C.extension (fst c)) v)
    ∙ cong (fst (fst (Stem.stabilize 9 8))) (sym (computes-on (fst c) v))

  projects : (c : Choice) (x : fst Nine) → fst top (fst (section c) x) ≡ x
  projects c x = project-entry c (invEq (fst axes) x) ∙ secEq (fst axes) x

Section = Σ[ h ∈ GroupHom Nine Cone ] ((x : fst Nine) → fst top (fst h x) ≡ x)

opaque
  split : T.∥ Section ∥₁
  split = T.map (λ c → section c , projects c) possible
