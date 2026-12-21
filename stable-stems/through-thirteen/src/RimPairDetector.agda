{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairDetector where

-- Adjunction turns the collapse of the suspended Moore model into
-- a double-loop detector. The truncation loses no information in
-- degree 18, and Freudenthal reflects the factor of two back to C.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import HopfKernel.AttachmentKernel using (post-injective)
open import SuspendedClasses using (step; normalize)
open import RimPairConnected using (module Pair)
open import RimPairMoore using (V; Model)
import RimPairConnected as Pairing
import RimPairKernel
import LowMooreAdjoint as Adj
open IsGroupHom
open ST using (∣_∣₂)

private
  abstract
    up-null : {X Y Z : Pointed₀} (j : Adj.S X →∙ Y) (u : Y →∙ Ω Z) (n : ℕ)
      (x : π' (suc n) X) → isInKer (π'∘∙Hom n (Adj.down (u ∘∙ j))) x →
      isInKer (π'∘∙Hom (suc n) u)
        (fst (π'∘∙Hom (suc n) j) (fst (suspMapπ'Hom {A = X} n) x))
    up-null j u n = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ g p → cong ∣_∣₂
        (cong (λ w → u ∘∙ (j ∘∙ w)) (sym (normalize n g))
         ∙ sym (∘∙-assoc u j (Adj.s g))
         ∙ sym (Adj.natural (Adj.down (u ∘∙ j)) g ∙ cong (_∘∙ Adj.s g) (Adj.cancel (u ∘∙ j))))
        ∙ cong (ST.map Adj.up) p ∙ cong ∣_∣₂ Adj.up-zero

module At (v : V) (cw : isConnectedFun 13 (fst (Pair.f v)))
  (m : Model v) (p : fst (snd (snd m)) (P.inl tt) ≡ north) where
  module K = RimPairKernel.At v m p
  C = Pairing.At.C v
  Z = K.Y
  U = Tr.hLevelTrunc∙ 21 (Susp∙ (typ Z))

  private
    trunc : Susp∙ (typ Z) →∙ U
    trunc = Tr.∣_∣ₕ , refl
    cC : isConnected 14 (typ C)
    cC = isConnectedCofib 12 {f = fst (Pair.f v)} cw
    cZ : isConnected 18 (typ Z)
    cZ = isConnectedCofib 16 {f = fst K.f} (snd (snd (snd m)))
    abstract
      unit : Z →∙ Ω U
      unit = Ω→ trunc ∘∙ toSuspPointed Z

      detect : isConnectedFun 20 (fst unit)
      detect = isConnectedComp _ _ 20
        (isConnectedΩ→ 20 trunc (truncation-unit-connected 21))
        (isConnectedFunSubtr 20 14 _ (isConnectedσ 16 {A = Z} cZ))

  d : C →∙ Ω (Ω U)
  d = Adj.down (unit ∘∙ K.j)

  abstract
    connected : isConnected 19 (typ U)
    connected = isConnectedFun→isConnected 19 (isConnectedFunCancel (fst trunc) (λ _ → tt) 18
      (isConnectedFunSubtr 18 3 (fst trunc) (truncation-unit-connected 21))
      (isConnected→isConnectedFun 19 (isConnectedSusp 18 cZ)))

    kernel : (x : π' 17 C) → isInKer (π'∘∙Hom 16 d) x →
      pos 2 ℤ[ π'Gr 16 C ]· x ≡ 1π' 17
    kernel x q = sym (retEq e _) ∙ cong (invEq e)
      (homPresℤ· E x (pos 2) ∙ K.kernel (fst E x)
        (post-injective 17 unit detect _ (up-null K.j unit 16 x q))
        ∙ sym (pres1 (snd E))) ∙ retEq e _
      where
      E : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 16 C) (π'Gr 17 K.S)
      E = suspMapπ'Hom {A = C} 16
      e : π' 17 C Cubical.Foundations.Equiv.≃ π' 18 K.S
      e = fst (step C 12 16 cC (7 , refl))
