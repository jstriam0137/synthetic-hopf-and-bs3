{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveCoextensionSquare where

-- A homomorphism on π₇(S⁴) killing suspensions factors through the
-- integral Hopf invariant. If its value on q has period two, it
-- consequently kills the Whitehead square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; distrℤ·)
open import HopfKernel.Brunerie using (module Quaternionic)
open import HopfKernel.WhiteheadSquare using (module Four)
open import StemSeven.JamesFibre using (Map; Chart)
import StemSeven.JamesSuspension as S
import UnstableQuaternion as Split

module W = Quaternionic
private
  open IsGroupHom
  H = GroupHom-HopfInvariant-π' 2
  B = π'Gr 6 (S₊∙ 7)
  id₇ : fst B
  id₇ = ST.∣ idfun∙ (S₊∙ 7) ∣₂

module Test (q : Map) (s : Chart q) (T : Group₀) (f : GroupHom W.G T)
  (on-susp : (a : π' 6 (S₊∙ 3)) → isInKer f (fst S.first a))
  (twice : pos 2 ℤ[ T ]· fst f ST.∣ q ∣₂ ≡ GroupStr.1g (snd T)) where

  private
    module K = GroupStr (snd T)
    module D = Split.Given q s 5
    x = fst f ST.∣ q ∣₂
    χ : GroupHom ℤGroup T
    χ = (_ℤ[ T ]· x) , makeIsGroupHom (distrℤ· T x)
    value = compGroupHom H χ

    unit : (k : ℤ) → abs k ≡ 1 → fst χ k ≡ x
    unit k p with abs→⊎ k 1 p
    ... | inl r = cong (fst χ) r ∙ K.·IdR _
    ... | inr r = cong (fst χ) r ∙ GroupTheory.·CancelL T x
      (K.·InvR x ∙ sym twice ∙ cong (x K.·_) (K.·IdR x))

    two : (k : ℤ) → abs k ≡ 2 → fst χ k ≡ K.1g
    two k p with abs→⊎ k 2 p
    ... | inl r = cong (fst χ) r ∙ twice
    ... | inr r = cong (fst χ) r ∙ ℤ·-negsuc T 1 x
      ∙ cong K.inv twice ∙ GroupTheory.inv1g T

    on-id : fst f (fst D.post id₇) ≡ fst value (fst D.post id₇)
    on-id = cong (fst f) p ∙ sym (unit _ (S.unit q s)) ∙ cong (fst value) (sym p)
      where p = cong ST.∣_∣₂ (∘∙-idˡ q)

    on-sphere : (b : fst B) → fst f (fst D.post b) ≡ fst value (fst D.post b)
    on-sphere b = cong (fst g) path ∙ homPresℤ· g id₇ k ∙ cong (k ℤ[ T ]·_) on-id
      ∙ sym (homPresℤ· v id₇ k) ∙ cong (fst v) (sym path)
      where
      g = compGroupHom D.post f
      v = compGroupHom D.post value
      k = fst (πₙ'Sⁿ-gen-by-idfun 6 b)
      path = snd (πₙ'Sⁿ-gen-by-idfun 6 b)

    agree : (z : fst W.G) → fst f z ≡ fst value z
    agree z = cong (fst f) (sym path) ∙ pres· (snd f) _ _
      ∙ cong₂ K._·_ (on-sphere b) (on-susp a ∙ sym
         (cong (fst χ) (S.first-invariant a) ∙ pres1 (snd χ)))
      ∙ sym (pres· (snd value) _ _) ∙ cong (fst value) path
      where
      b = fst (invEq (fst D.splitting) z)
      a = snd (invEq (fst D.splitting) z)
      path = sym (D.formula b a) ∙ secEq (fst D.splitting) z

  abstract
    kills : isInKer f W.square
    kills = agree W.square ∙ two _ Four.whitehead-invariant
