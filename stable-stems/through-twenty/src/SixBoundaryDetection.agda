{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixBoundaryDetection where

-- Evaluate H₆ on a boundary class with an arbitrary parameter space.
-- Twice the unit is obtained exactly when the boundary generates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import LoopSquare using (module On)
open import LoopSquareNatural using (loop-ext)
open import Puppe using (module Loops; module Spheres)
open import SixBoundaryBasis using (I₁₁; id₁₁; unit; Spans)
import LoopHopf
open ST using (∣_∣₂)

module L = LoopHopf.Between (S₊∙ 5) (S₊∙ 10)
module R = Loops (S₊∙ 11)
module Test (h : L.James) {Z : Pointed₀} (g : Z →∙ S₊∙ 10) where
  s = unit ∘∙ g
  b : (S₊∙ 11 →∙ S₊∙ 6) → Z →∙ Cubical.Homotopy.Loopspace.Ω (S₊∙ 6)
  b v = Ω→ v ∘∙ s
  D = R.H Z
  T₀ = L.H h 9
  read : GroupHom I₁₁ D
  read = compGroupHom (GroupEquiv→GroupHom (Spheres.sphere (S₊∙ 10) 9)) (R.pull g)
  detect = compGroupHom T₀ read
  Twice = ∣ On.square (S₊∙ 11) ∘∙ s ∣₂ ≡ ∣ const∙ _ _ ∣₂
  open GroupStr (snd D)

  abstract
    at-unit : fst read id₁₁ ≡ ∣ s ∣₂
    at-unit = cong ∣_∣₂ (loop-ext (λ x → sym (rUnit (fst s x))))

    at-v : (v : S₊∙ 11 →∙ S₊∙ 6) → fst detect ∣ v ∣₂ ≡ ∣ h ∘∙ b v ∣₂
    at-v v = cong (fst (R.pull g)) (Iso.ret (fst (L.Target.adj 9)) (ST.map (h ∘∙_) (fst (L.Source.down 9) ∣ v ∣₂)))
      ∙ cong ∣_∣₂ (loop-ext (λ _ → refl))

    twice-unit : pos 2 ℤ[ D ]· fst read id₁₁ ≡ ∣ On.square (S₊∙ 11) ∘∙ s ∣₂
    twice-unit = cong (pos 2 ℤ[ D ]·_) at-unit ∙ cong (∣ s ∣₂ ·_) (·IdR ∣ s ∣₂)
      ∙ cong ∣_∣₂ (loop-ext (λ _ → refl))

    forces : isInIm T₀ (pos 2 ℤ[ I₁₁ ]· id₁₁) → (v : S₊∙ 11 →∙ S₊∙ 6)
      → Spans ∣ v ∣₂ → ∣ b v ∣₂ ≡ ∣ const∙ _ _ ∣₂ → Twice
    forces hit v span p = T.rec (ST.squash₂ _ _) (λ { (a , t) → T.rec (ST.squash₂ _ _)
      (λ { (n , q) → sym twice-unit ∙ sym (homPresℤ· read id₁₁ (pos 2))
        ∙ cong (fst read) (sym t) ∙ cong (fst detect) (sym q)
        ∙ homPresℤ· detect ∣ v ∣₂ n ∙ cong (n ℤ[ D ]·_) kill ∙ rUnitℤ· D n })
      (span a) }) hit
      where
      kill : isInKer detect ∣ v ∣₂
      kill = at-v v ∙ cong (ST.map (h ∘∙_)) p ∙ cong ∣_∣₂ (loop-ext λ _ → snd h)
