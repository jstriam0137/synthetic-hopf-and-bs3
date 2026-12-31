{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicMooreBound where

-- With π₂₂ cyclic of order three and π₂₃ zero, a gap in
-- cohomology in degree 24 leaves only the Moore-space correction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HopfKernel.AttachmentKernel using (post-injective)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import CellObstruction using (Null; pointed)
open import RelativeMultiple using (Killed)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (send)
import FibreConeExcision
import CyclicMooreComparison as Moore

open Moore using (M)

module At (n : ℕ) (exponent : Killed n (π'Gr 23 M)) (G : Pointed₀) (c : isConnected 23 (typ G))
    (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G) ∥₁)
    (gap : isContr (π' 23 G))
    (vanish : (A : AbGroup ℓ-zero) (f : typ G → EM A 24) → Null f) where
  private
    module From (h : M →∙ G) (ch : isConnectedFun 24 (fst h)) where
      module C = FibreConeExcision.Attachment 23 22 3 refl Moore.connected h
        (isConnectedFunSubtr 4 20 _ ch)
      open C using (Y; j)
      Z : Pointed₀
      Z = Tr.hLevelTrunc 26 (typ Y) , Tr.∣ pt Y ∣ₕ
      t : Y →∙ Z
      t = Tr.∣_∣ₕ , refl
      ct : isConnectedFun 26 (fst t)
      ct = elim.isConnectedPrecompose (fst t) 26 (λ D → Tr.elim (λ x → snd (D x)) , λ _ → refl)
      cZ : isConnected 25 (typ Z)
      cZ = isConnectedFun→isConnected 25 (isConnectedFunCancel (fst t) (λ _ → tt) 24
        (isConnectedFunSubtr 24 2 (fst t) ct) (isConnected→isConnectedFun 25 (isConnectedCofib 23 ch)))
      model = connected-truncated-model 22 Z cZ (Tr.isOfHLevelTrunc 26)
      zero : (f : typ G → typ Z) → Null f
      zero = subst (λ W → (f : typ G → W) → Null f) (ua (fst (snd model))) (vanish (fst model))

      abstract
        trivial : (x : π' 24 G) → isInKer (π'∘∙Hom 23 j) x
        trivial = S.elim (λ _ → S.isSetPathImplicit) λ u →
          post-injective 23 t ct _ (pointed (t ∘∙ (j ∘∙ u))
            (T.map (λ { (z , p) → z , cong (_∘ fst u) p }) (zero (fst t ∘ fst j))))

        bound : Killed n (π'Gr 23 G)
        bound x = T.rec (S.squash₂ _ _) (λ { (v , p) → subst
          (λ z → pos n ℤ[ π'Gr 23 G ]· z ≡ 1π' 24) p
          (send {n = n} (π'∘∙Hom 23 h) v (exponent v)) }) (C.kernel x (trivial x))

  abstract
    bound : Killed n (π'Gr 23 G)
    bound x = T.rec (S.squash₂ _ _) (λ e → T.rec (S.squash₂ _ _)
      (λ { (h , ch) → From.bound h ch x }) (Moore.On.comparison G c e gap)) chart

module On = At 4
