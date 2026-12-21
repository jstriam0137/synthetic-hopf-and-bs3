{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicStableNull where

-- The missing adjacent path has a specified component after reading
-- the second James stage in ΩS⁵. This choice uses a common origin on
-- the high spheres and finite descent through the seventh stem.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; botᵣIso; suspMapπ'Hom)
open import ThirdEndpoints using (module Axis)
open import SevenFibreHopf using (module Adj)
open import ThirdSquare using (Good)
open import ThirdStageRaise using (step)
open import CubicDegreeSystems using (γ; module At)
open import SuspendedClasses using (pointed; normalize; compose-class)
import RimTen
open import RimInjection using (b)
import BetaOne as B
import StemSeven.JamesReading as J
import CubicDescent

module Low (c : Good) where
  module A = At c

  private
    module D = J.M.InDegree 6
    module L = Adj (S₊∙ 4) 6
    u : S₊∙ 7 →∙ Ω (S₊∙ 5)
    u = J.read-word ∘∙ A.y
    v : S₊∙ 10 →∙ Ω (S₊∙ 5)
    v = J.read-word ∘∙ (A.y ∘∙ γ)
    f = botᵣ {A = S₊∙ 4} 7 u
    g = suspFun∙ (fst γ)
    adj = botᵣIso {A = S₊∙ 4} 10

    abstract
      value : ∣ f ∣₂ ≡ ∣ B.α₁ 0 ∣₂
      value = cong (fst L.up)
        (pointed (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
          u (J.M.read ∘∙ (J.M.bottom ∘∙ A.f)) refl)
        ∙ D.realize-bottom ∣ A.f ∣₂
        ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 4} 6)) A.same
        ∙ Good.raised c

      first : Axis.Killed 0 ∣ f ∣₂
      first = subst (Axis.Killed 0) (sym value) (B.three 0)

      second : Axis.Killed 3 ∣ g ∣₂
      second = subst (Axis.Killed 3) (sym (step 2)) (B.three 3)

      natural : botᵣ {A = S₊∙ 4} 10 v ≡ f ∘∙ g
      natural = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

      unit : botᵣ {A = S₊∙ 4} 10 (const∙ _ _) ≡ const∙ _ _
      unit = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

      lower : f ∘∙ g ≡ const∙ _ _ → v ≡ const∙ _ _
      lower t = isoFunInjective adj v (const∙ _ _) (natural ∙ t ∙ sym unit)

  abstract
    square : ∣ A.A.f ∘∙ γ ∣₂ ≡ fst RimTen.E ∣ Good.a c ∘∙ B.α₁ 1 ∣₂
    square = cong (fst (π'∘∙Hom 9 A.A.f)) (sym (B.step 1))
      ∙ cong ∣_∣₂ (cong₂ _∘∙_ (sym (normalize 5 (Good.a c))) (sym (normalize 8 (B.α₁ 1))))
      ∙ sym (compose-class 1 (Good.a c) (B.α₁ 1))
      ∙ cong ∣_∣₂ (normalize 8 (Good.a c ∘∙ B.α₁ 1))

    zero : ∣ A.y ∘∙ γ ∣₂ ≡ 1π' 10
    zero = cong ∣_∣₂ (∘∙-assoc b A.f γ)
      ∙ cong (fst (π'∘∙Hom 9 b)) (cong (ST.map (_∘∙ γ)) A.same ∙ square)
      ∙ Good.kernel c

  module Above = CubicDescent.At f g first second

  abstract
    selected : ∥ J.read-word ∘∙ (A.y ∘∙ γ) ≡ const∙ _ _ ∥₂
    selected = ST.map lower Above.selected

    vanishes : T.∥ A.U.LeftNull ∥₁
    vanishes = Iso.fun ST.PathIdTrunc₀Iso zero
