{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreAttach where

-- The marked order-four class extends to the suspension of C(4).
-- Pull back along C(8) → C(4) to absorb the residual obstruction
-- on the top cell. The composite with Ev is zero by coprimality.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
import Puppe
import LowMoore
open import LowMooreAdjoint
open import LowMooreChange using (Change; change; module Given)

private
  module A = LowMoore.Space 4 8
  module B = LowMoore.Space 4 4
  K = A.M
  Y = S₊∙ 3
  module L = Puppe.Loops Y
  module R = Puppe.Spheres (S₊∙ 2)
  module P = L.Sequence B.degree
  D = π'Gr 5 Y
  G = L.H B.M
  H = L.H (S₊∙ 9)
  e = GroupEquiv→GroupHom (R.sphere 4)
  open IsGroupHom

record Extension (η : S Y →∙ Y) (ν : fst D) : Type₀ where
  field
    t : S K →∙ Y
    restrict : ∣ t ∘∙ s A.bottom ∣₂ ≡ ν
    left : ∣ η ∘∙ s t ∣₂ ≡ ∣ const∙ _ _ ∣₂
    right : (v : S₊∙ 9 →∙ K) → ∣ t ∘∙ s v ∣₂ ≡ 1π' 10

module Input
  (seven : GroupEquiv (ℤGroup/ 2) (π'Gr 6 Y))
  (eight : GroupEquiv (ℤGroup/ 2) (π'Gr 7 Y))
  (ten : GroupEquiv (ℤGroup/ 15) (π'Gr 9 Y))
  (η : S Y →∙ Y)
  (vanishes : (u : S₊∙ 6 →∙ Y) → ∣ η ∘∙ s u ∣₂ ≡ 1π' 7) where
  private
    module C = Chart 1 (L.H (S₊∙ 6)) (compGroupEquiv seven (R.sphere 5))
    module O = Chart 14 H (compGroupEquiv ten (R.sphere 8))

    abstract
      exponent : (x : fst G) → pos 4 ℤ[ L.H (S₊∙ 5) ]· fst P.restrict x ≡ ∣ const∙ _ _ ∣₂ →
        pos 8 ℤ[ G ]· x ≡ ∣ const∙ _ _ ∣₂
      exponent x p = multiply G x 2 4
        ∙ PT.rec (ST.squash₂ _ _) (λ { (v , q) → cong (pos 2 ℤ[ G ]·_) (sym q)
          ∙ sym (homPresℤ· P.collapse v (pos 2)) ∙ cong (fst P.collapse) (C.period v)
          ∙ pres1 (snd P.collapse) })
          (ker∈im (P.at-cone _) (homPresℤ· P.restrict x (pos 4) ∙ p))

      odd : (x : fst G) → pos 8 ℤ[ G ]· x ≡ ∣ const∙ _ _ ∣₂ →
        (v : S₊∙ 9 →∙ B.M) → fst (L.pull v) x ≡ ∣ const∙ _ _ ∣₂
      odd x p v = let u = L.pull v ; y = fst u x in
        sym (snd (inverse 15 8 2 1 refl) H y (O.period y))
        ∙ cong (pos 2 ℤ[ H ]·_) (sym (homPresℤ· u x (pos 8)) ∙ cong (fst u) p ∙ pres1 (snd u))
        ∙ rUnitℤ· H (pos 2)

    module Build (u : S₊∙ 6 →∙ Y) (four : pos 4 ℤ[ D ]· ∣ u ∣₂ ≡ 1π' 6) where
      abstract
        lift : PT.∥ Σ[ h ∈ (B.M →∙ Ω Y) ] h ∘∙ B.bottom ≡ down u ∥₁
        lift = PT.map (λ q → B.Cone.specified-extension (down u) q ,
          B.Cone.specified-extension-codomain (down u) q)
          (Iso.fun ST.PathIdTrunc₀Iso (R.natural 4 4 B.degree u
            ∙ cong (fst e) (B.Into.times Y ∣ u ∣₂ ∙ four) ∙ pres1 (snd e)))

      module With (h : B.M →∙ Ω Y) (p : h ∘∙ B.bottom ≡ down u) (c : Change) where
        g = Change.reduce c
        t₄ = up h
        t = t₄ ∘∙ s g

        abstract
          restrict : t₄ ∘∙ s B.bottom ≡ u
          restrict = sym (natural h B.bottom) ∙ cong up p ∙ cancel u

          killed : pos 8 ℤ[ G ]· ∣ h ∣₂ ≡ ∣ const∙ _ _ ∣₂
          killed = exponent ∣ h ∣₂
            (cong (pos 4 ℤ[ L.H (S₊∙ 5) ]·_) (cong ∣_∣₂ p) ∙ sym (homPresℤ· e ∣ u ∣₂ (pos 4))
              ∙ cong (fst e) four ∙ pres1 (snd e))

        result : Extension η ∣ u ∣₂
        Extension.t result = t
        Extension.restrict result = cong ∣_∣₂ (∘∙-assoc t₄ (s g) (s A.bottom)
          ∙ cong (t₄ ∘∙_) (Change.bottom c) ∙ restrict)
        Extension.left result = cong ∣_∣₂ (cong (η ∘∙_) (composition t₄ (s g))
          ∙ sym (∘∙-assoc η (s t₄) (s (s g))))
          ∙ Given.kill eight c (η ∘∙ s t₄)
            (cong ∣_∣₂ (∘∙-assoc η (s t₄) (s (s B.bottom))
              ∙ cong (η ∘∙_) (sym (composition t₄ (s B.bottom)))) ∙ vanishes _)
        Extension.right result v = cong ∣_∣₂ (∘∙-assoc t₄ (s g) (s v)
          ∙ cong (t₄ ∘∙_) (sym (composition g v)) ∙ sym (natural h (g ∘∙ v)))
          ∙ cong (ST.map up) (odd ∣ h ∣₂ killed (g ∘∙ v)) ∙ cong ∣_∣₂ up-zero

  abstract
    extend : (x : fst D) → pos 4 ℤ[ D ]· x ≡ 1π' 6 → PT.∥ Extension η x ∥₁
    extend = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → PT.squash₁ _ _))
      λ u four → PT.rec PT.squash₁ (λ { (h , p) → PT.map (Build.With.result u four h p) change })
        (Build.lift u four)
