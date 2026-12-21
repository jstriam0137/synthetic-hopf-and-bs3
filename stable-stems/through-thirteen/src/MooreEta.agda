{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEta where

-- A choice-free reading of π₂₀(M(ℤ/2,12)) by extension of η.
-- Two extensions agree after precomposition with any class in this
-- degree. On the bottom cell this is immediate. Over the involution
-- compare first with a coextension and use the outer Toda variation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙; north; south; merid)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import StableStems.Range using (module Stem)
open import NinthStemCandidate using (left; middle; right; left-zero; right-zero; module Bracket)
import HigherStems.TodaCofiber as Toda
import HigherStems.TodaNullVariation as Variation
import StemSeven.EtaPre as Pre
import MuPeriod
import MooreToda
import JamesExact
open IsGroupHom

module C = Toda.For left middle right
M = C.Middle.Cofiber
H = π'Gr 19 M
D = π'Gr 19 (S₊∙ 12)
G = π'Gr 19 (S₊∙ 13)
N = Stem.G 9 0
include = π'∘∙Hom 19 C.Middle.quotient
top = π'∘∙Hom 19 C.collapse
mark = ∣ suspFun∙ (fst right) ∣₂
post = π'∘∙Hom 19 left
evaluate : Bracket.LeftNull → GroupHom H N
evaluate p = π'∘∙Hom 19 (C.extension p)

private
  module A = GroupStr (snd H)
  module B = GroupStr (snd N)
  module U = GroupStr (snd G)
  module J = JamesExact.Cell 10 (sphereConnected 12) 10 middle
  module L = Variation.For left middle right

  abstract
    agrees : C.collapse ≡ J.project
    agrees = ΣPathP (funExt (λ { (P.inl tt) → refl ; (P.inr x) → refl ; (P.push y i) → refl }) , refl)

abstract
  exact : (x : fst H) → isInKer top x → isInIm include x
  exact x h = J.At.exact 19 (3 , refl) x
    (cong (λ f → fst (π'∘∙Hom 19 f) x) (sym agrees) ∙ h)

  bottom : (v : fst D) → isInKer top (fst include v)
  bottom = S.elim (λ _ → S.isSetPathImplicit) λ u →
    cong ∣_∣₂ (constantPointed≡ (C.collapse ∘∙ (C.Middle.quotient ∘∙ u))
      (funExt λ _ → sym (merid (pt (S₊∙ 12)))))

  alternatives : (x : fst H) → (fst top x ≡ U.1g) ⊎ (fst top x ≡ mark)
  alternatives x = MooreToda.Projection.either _ (MooreToda.Projection.killed x)

  projects : (q : Bracket.RightNull) → fst top ∣ C.coextension q ∣₂ ≡ mark
  projects q = cong ∣_∣₂ (C.coextension-collapse q)

  restrict : (p : Bracket.LeftNull) (v : fst D) → fst (evaluate p) (fst include v) ≡ fst post v
  restrict p = S.elim (λ _ → S.isSetPathImplicit) λ w →
    cong ∣_∣₂ (sym (∘∙-assoc (C.extension p) C.Middle.quotient w)
      ∙ cong (_∘∙ w) (C.extension-restrict p))

  first : T.∥ Bracket.LeftNull ∥₁
  first = Iso.fun S.PathIdTrunc₀Iso left-zero

  last : T.∥ Bracket.RightNull ∥₁
  last = Iso.fun S.PathIdTrunc₀Iso right-zero

module Compare (p r : Bracket.LeftNull) where
  private
    f = evaluate p
    g = evaluate r
    Same : fst H → Type₀
    Same x = fst f x ≡ fst g x

    abstract
      kernel : (x : fst H) → isInKer top x → Same x
      kernel x t = T.rec (B.is-set _ _) (λ { (v , e) → cong (fst f) (sym e)
        ∙ restrict p v ∙ sym (restrict r v) ∙ cong (fst g) e }) (exact x t)

      along : (q : Bracket.RightNull) → Same ∣ C.coextension q ∣₂
      along q = cong ∣_∣₂ (C.factorization p q) ∙ L.left-variation p r q
        (cong ∣_∣₂ (cong (L.left-difference p r ∘∙_) (Pre.With.to-normal right))
         ∙ MuPeriod.outer ∣ L.left-difference p r ∣₂)
        ∙ sym (cong ∣_∣₂ (C.factorization r q))

      transfer : (x y : fst H) → fst top x ≡ fst top y → Same y → Same x
      transfer x y e v = GroupTheory.·CancelR N (fst f (A.inv y))
        (sym (pres· (snd f) x (A.inv y)) ∙ kernel (x A.· A.inv y)
           (pres· (snd top) x _ ∙ cong₂ U._·_ e (presinv (snd top) y) ∙ U.·InvR _)
         ∙ pres· (snd g) x _ ∙ cong (fst g x B.·_) (presinv (snd g) y
           ∙ cong B.inv (sym v) ∙ sym (presinv (snd f) y)))

  abstract
    same : (x : fst H) → Same x
    same x = Sum.rec (kernel x)
      (λ h → T.rec (B.is-set _ _) (λ q → transfer x _ (h ∙ sym (projects q)) (along q)) last)
      (alternatives x)

private
  read : fst H → T.∥ Bracket.LeftNull ∥₁ → fst N
  read x = T.rec→Set B.is-set (λ p → fst (evaluate p) x) (λ p r → Compare.same p r x)

  value : fst H → fst N
  value x = read x first

  abstract
    computes : (p : Bracket.LeftNull) (x : fst H) → value x ≡ fst (evaluate p) x
    computes p x = cong (read x) (T.squash₁ first T.∣ p ∣₁)

    hom : IsGroupHom (snd H) value (snd N)
    hom = makeIsGroupHom λ x y → T.rec (B.is-set _ _) (λ p →
      computes p _ ∙ pres· (snd (evaluate p)) x y
       ∙ cong₂ B._·_ (sym (computes p x)) (sym (computes p y))) first

eta : GroupHom H N
eta = value , hom

abstract
  computes-on : (p : Bracket.LeftNull) (x : fst H) → fst eta x ≡ fst (evaluate p) x
  computes-on = computes

  on-bottom : (v : fst D) → fst eta (fst include v) ≡ fst post v
  on-bottom v = T.rec (B.is-set _ _) (λ p → computes p _ ∙ restrict p v) first

  on-lift : (p : Bracket.LeftNull) (q : Bracket.RightNull) →
    fst eta ∣ C.coextension q ∣₂ ≡ Bracket.value (p , q)
  on-lift p q = computes p _ ∙ cong ∣_∣₂ (C.factorization p q)
