{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SeventhBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import StemSeven.CellCollapse
import StemSeven.ConeBoundary as B
import StemSeven.CubeSuspension as S
import StemSeven.ConeFactor as F
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import StemSeven.PairCollapse using (inc)

module At {A : Type₀} (w : S₊ 7 → A) where
  k = 7
  m = 8
  V = A
  W = P.cofib w
  G = coHomGr m W
  module D = B.On 6 w
  open S.On 6 (S₊ k) using (up)
  private
    abstract
      kernel : (g : V → coHomK k) → fst D.δ ST.∣ g ∘ w ∣₂ ≡ 0ₕ m
      kernel g = cong ST.∣_∣₂ (funExt λ
        { (P.inl tt) → refl
        ; (P.inr x) → sym (Kn→ΩKn+1 k (g x))
        ; (P.push z i) j → Kn→ΩKn+1 k (g (w z)) (i ∧ ~ j) })

    module Boundary (f : W → coHomK m) (e : f (P.inl tt) ≡ 0ₖ m)
      (p : (x : V) → f (P.inr x) ≡ 0ₖ m) where
      edge : (z : S₊ k) → 0ₖ m ≡ 0ₖ m
      edge z = sym e ∙∙ cong f (P.push z) ∙∙ p (w z)
      g : S₊ k → coHomK k
      g z = ΩKn+1→Kn k (edge z)

      square : (z : S₊ k) → PathP (λ i → e i ≡ p (w z) i)
        (cong f (P.push z)) (Kn→ΩKn+1 k (g z))
      square z = subst (λ h → PathP (λ i → e i ≡ p (w z) i) (cong f (P.push z)) h)
        (sym (Iso.sec (Iso-Kn-ΩKn+1 k) (edge z)))
        (doubleCompPath-filler (sym e) (cong f (P.push z)) (p (w z)))

      agree : (x : W) → f x ≡ up g (collapse x)
      agree (P.inl tt) = e
      agree (P.inr x) = p x
      agree (P.push z i) j = square z j i


  abstract
    kill : (g : A → coHomK 7) → fst D.δ ST.∣ g ∘ w ∣₂ ≡ 0ₕ 8
    kill = kernel
    lift-class : (x : coHom 8 W) → coHomFun 8 (inc w) x ≡ 0ₕ 8 → isInIm D.δ x
    lift-class = coHomPointedElim 7 (P.inl tt) (λ _ → isPropΠ (λ _ → T.squash₁))
      λ f e p → T.map (λ r → ST.∣ Boundary.g f e (funExt⁻ r) ∣₂ ,
        sym (cong ST.∣_∣₂ (funExt (Boundary.agree f e (funExt⁻ r)))))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘ inc w} {b = λ _ → 0ₖ 8}) p)
