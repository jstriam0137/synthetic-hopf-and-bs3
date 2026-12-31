{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaHalf where

-- For every extension over the mod-two Moore space, composition
-- with the coextension of η gives a half of its restriction times η².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout using (inl; inr; push)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (η)
open import LoopSquare using (module On)
open import LoopSquareNatural using (loop-ext)
open import SuspendedCofiber using (module Additivity)
open import HigherStems.ScalarComposition using (target-degree)
import Puppe
import Toda
import MooreUnitPair as P
import MooreUnitAction as Action
open ST using (∣_∣₂)

module Symbol = Toda.Triple (idfun∙ (S₊∙ 11)) P.degree (η 8)
candidate = Symbol.coextension

abstract
  exists : T.∥ Symbol.Right ∥₁
  exists = Iso.fun ST.PathIdTrunc₀Iso
    (target-degree (η 7) 2 ∙ Chart.period 1 _ (first 8) ∣ η 8 ∣₂)

  top : (q : Symbol.Right) → P.top ∘∙ candidate q ≡ η 9
  top q = cong (_∘∙ candidate q) (ΣPathP (funExt eq , refl)) ∙ Symbol.lift q
    where
    eq : (x : typ P.M) → fst P.top x ≡ fst Symbol.projection x
    eq (inl tt) = refl
    eq (inr _) = refl
    eq (push _ t) = refl

open import Cubical.Data.Nat using (ℕ; suc)
open SuspendedCofiber.Adjunction using (up∙; up; up∙-composition)
import LowMooreAdjoint as Single

module Into (Y : Pointed₀) where
  private
    abstract
      pointwise : (n : ℕ) (x : S₊∙ (suc n) →∙ Ω Y) →
        pos 2 ℤ[ π'Gr n (Ω Y) ]· ∣ x ∣₂ ≡ ∣ On.square Y ∘∙ x ∣₂
      pointwise n x = sym (homPresℤ· (Additivity.start n Y) ∣ x ∣₂ (pos 2))
        ∙ cong (∣ x ∣₂ V.·_) (V.·IdR ∣ x ∣₂)
        ∙ cong ∣_∣₂ (loop-ext {g = On.square Y ∘∙ x} λ _ → refl)
        where module V = GroupStr (snd (Puppe.Loops.H Y (S₊∙ (suc n))))

  abstract
    double : (n : ℕ) {X : Pointed₀} (f : up 1 X →∙ Y) (t : S₊∙ (suc n) →∙ X) →
      (s : X →∙ X) → ∣ On.square Y ∘∙ Single.down f ∣₂ ≡ ∣ Single.down f ∘∙ s ∣₂ →
      pos 2 ℤ[ π'Gr (suc n) Y ]· ∣ f ∘∙ Single.s t ∣₂ ≡ ∣ f ∘∙ Single.s (s ∘∙ t) ∣₂
    double n {X} f t s h = cong (pos 2 ℤ[ π'Gr (suc n) Y ]·_)
        (sym (cong ∣_∣₂ (send t))) ∙ sym (homPresℤ· (Additivity.step n Y)
          ∣ Single.down f ∘∙ t ∣₂ (pos 2))
      ∙ cong (ST.map Single.up) (pointwise n (Single.down f ∘∙ t)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (On.square Y) (Single.down f) t))
        ∙ cong (ST.map (_∘∙ t)) h ∙ cong ∣_∣₂ (∘∙-assoc (Single.down f) s t))
      ∙ cong ∣_∣₂ (send (s ∘∙ t))
      where
      send : (u : S₊∙ (suc n) →∙ X) → Single.up (Single.down f ∘∙ u) ≡ f ∘∙ Single.s u
      send u = Single.natural (Single.down f) u ∙ cong (_∘∙ Single.s u) (Single.cancel f)
