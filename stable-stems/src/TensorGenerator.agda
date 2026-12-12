{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos; -_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup; negEquivℤ)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import Cubical.Homotopy.HopfInvariant.Brunerie using (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs; Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-⌣)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗ; -ₕDistₗᵣ)
open import Cubical.ZCohomology.Groups.SphereProduct using (H²-S²×S²-genₗ; H²-S²×S²-genᵣ)
import Cubical.HITs.SetTruncation as ST
open import TorusSmallRestriction using (BT)
import TorusEulerSquare as Euler
import MixedProjectiveMapAxes as Axis
open import TensorSeven using (Bottom; module CP; line; c₂; p₁; p₂; p₃; triple)
open import TensorSlant using (S; Pair; top)

H = coHomGr 6 Bottom

private
  T : coHom 2 S → fst H
  T a = coHomFun 2 p₁ a ⌣ (coHomFun 2 p₂ a ⌣ coHomFun 2 p₃ a)
  standard = T Axis.generator
  pair-class = H²-S²×S²-genₗ ⌣ H²-S²×S²-genᵣ

  abstract
    standard-unit : GroupEquiv H ℤGroup
    standard-unit = compGroupEquiv (invGroupEquiv top)
      (GroupIso→GroupEquiv (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs 1 1))

    reads : fst (fst standard-unit) standard ≡ pos 1
    reads = cong (fst (fst (GroupIso→GroupEquiv (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs 1 1))))
      (retEq (fst top) pair-class) ∙ Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-⌣

    compose : (a : coHom 2 (typ BT)) →
      coHomFun 2 line (coHomFun 2 (CP.classifier 3) a) ≡ coHomFun 2 Axis.line a
    compose = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    negative : (a : coHom 2 S) → T (-ₕ a) ≡ -ₕ (T a)
    negative a = cong₂ _⌣_ (IsGroupHom.presinv (snd (coHomMorph 2 p₁)) a)
      (cong₂ _⌣_ (IsGroupHom.presinv (snd (coHomMorph 2 p₂)) a)
        (IsGroupHom.presinv (snd (coHomMorph 2 p₃)) a)
       ∙ -ₕDistₗᵣ 2 2 (coHomFun 2 p₂ a) (coHomFun 2 p₃ a))
      ∙ sym (-ₕDistₗ 2 4 (coHomFun 2 p₁ a) (coHomFun 2 p₂ a ⌣ coHomFun 2 p₃ a))

    signed : (triple ≡ standard) ⊎ (triple ≡ -ₕ standard)
    signed = choose Axis.line-signed
      where
      choose : Axis.Signed (coHomFun 2 Axis.line Euler.c) →
        (triple ≡ standard) ⊎ (triple ≡ -ₕ standard)
      choose (inl p) = inl (cong T (compose Euler.c ∙ p))
      choose (inr p) = inr (cong T (compose Euler.c ∙ p) ∙ negative Axis.generator)

  -- Orient the coordinate by the projective line class itself.
  module Orient (G : Group₀) (e : GroupEquiv G ℤGroup) (s t : fst G)
    (one : fst (fst e) s ≡ pos 1) where
    chart : (t ≡ s) ⊎ (t ≡ GroupStr.inv (snd G) s) →
      Σ[ f ∈ GroupEquiv G ℤGroup ] fst (fst f) t ≡ pos 1
    chart (inl p) = e , cong (fst (fst e)) p ∙ one
    chart (inr p) = compGroupEquiv e negEquivℤ ,
      cong -_ (cong (fst (fst e)) p ∙ IsGroupHom.presinv (snd e) s ∙ cong -_ one)

abstract
  coordinate : GroupEquiv H ℤGroup
  coordinate = fst (Orient.chart H standard-unit standard triple reads signed)

  coordinate-one : fst (fst coordinate) triple ≡ pos 1
  coordinate-one = snd (Orient.chart H standard-unit standard triple reads signed)

  expand : (v : fst H) → v ≡ fst (fst coordinate) v ℤ[ H ]· triple
  expand v = let f = fst coordinate
                 m = fst f v
    in sym (retEq f v) ∙ cong (invEq f) (sym (homPresℤ· (GroupEquiv→GroupHom coordinate) triple m
      ∙ cong (m ℤ[ ℤGroup ]·_) coordinate-one ∙ rUnitℤ·ℤ m)) ∙ retEq f _
