{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenRimForce where

-- A degree-two Hopf generator extending over J₂(S¹¹) forces H₆ on
-- π₂₃(S⁶) to hit the nonzero class of π₂₃(S¹¹). The argument uses
-- no choice of the extension over the 22-cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopExtension using (module Geometry; module R)
open Geometry using (module B; f)
open import LoopResidual using (post)
open import ElevenLoopDouble using (s; A₁₀; H; Zero; Double)
open import ElevenLoopRim using (G)
import LoopHopf
import JamesSquareExtension
open ST using (∣_∣₂)
open IsGroupHom

module L = LoopHopf.Between (S₊∙ 5) (S₊∙ 10)
I₁₁ = π'Gr 10 (S₊∙ 11)
u = ∣ idfun∙ (S₊∙ 11) ∣₂
Detect = (g : H) → Double g → ¬ Zero g
private
  module A = L.Source
  module C = L.Target

input : (t : B.stage →∙ S₊∙ 6) → π' 22 G → π' 23 (S₊∙ 6)
input t x = fst (A.up 21) (fst (π'∘∙Hom 21 (Ω→ t)) x)

module At (h : L.James) (w : S₊∙ 11 →∙ S₊∙ 6)
    (value : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· u) where

  private
    module With (t : B.stage →∙ S₊∙ 6) (p : t ∘∙ B.bottom ≡ w) where
      g = h ∘∙ Ω→ t

      abstract
        restrict : ∣ Ω→ t ∘∙ (f ∘∙ s) ∣₂ ≡ fst (A.down 9) ∣ w ∣₂
        restrict = cong ∣_∣₂ (sym (∘∙-assoc (Ω→ t) f s)
          ∙ cong (_∘∙ s) (sym (Ω→∘∙ t B.bottom) ∙ cong Ω→ p)
          ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) refl)

        identity : fst (C.down 9) u ≡ ∣ s ∣₂
        identity = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ x → sym (doubleCompPath-filler refl (fst s x) refl)))

        double : Double g
        double = post 9 h (Ω→ t) ∣ f ∘∙ s ∣₂ ∙ cong (fst (π'∘∙Hom 9 h)) restrict
          ∙ sym (Iso.ret (fst (C.adj 9)) (fst (π'∘∙Hom 9 h) (fst (A.down 9) ∣ w ∣₂)))
          ∙ cong (fst (C.down 9)) value ∙ homPresℤ· (C.down 9) u (pos 2)
          ∙ cong (pos 2 ℤ[ A₁₀ ]·_) identity

        dies : ((x : π' 22 G) → isInKer (L.H h 21) (input t x)) → Zero g
        dies z x = post 21 h (Ω→ t) x ∙ cong (fst (π'∘∙Hom 21 h)) (sym (Iso.ret (fst (A.adj 21)) v))
          ∙ sym (Iso.ret (fst (C.adj 21)) (fst (π'∘∙Hom 21 h) (fst (A.down 21) (fst (A.up 21) v))))
          ∙ cong (fst (C.down 21)) (z x) ∙ pres1 (snd (C.down 21))
          where
          v : π' 22 (Ω (S₊∙ 6))
          v = fst (π'∘∙Hom 21 (Ω→ t)) x

  abstract
    restricted : Detect → ∣ w ∘∙ R.W.w ∣₂ ≡ 1π' 21 →
      ¬ ((t : B.stage →∙ S₊∙ 6) → t ∘∙ B.bottom ≡ w →
          (x : π' 22 G) → isInKer (L.H h 21) (input t x))
    restricted d r z = T.rec Empty.isProp⊥ (λ { (t , p) →
      d (With.g t p) (With.double t p) (With.dies t p (z t p)) })
      (JamesSquareExtension.At.extend 9 w r)

    nonzero : Detect → ∣ w ∘∙ R.W.w ∣₂ ≡ 1π' 21 →
      ¬ ((x : π' 23 (S₊∙ 6)) → isInKer (L.H h 21) x)
    nonzero d r z = restricted d r (λ t _ x → z (input t x))
