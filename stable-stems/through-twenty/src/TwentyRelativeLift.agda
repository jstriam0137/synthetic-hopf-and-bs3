{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeLift where

-- Normalize the bottom and top cells and retain the Sq⁴ track.
-- Row six is selected by the single class in H⁶¹(D; 𝔽₂).

open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)

private module TwentyFoldLift where
  -- Lift through all ten coordinates while retaining the specified
  -- nullhomotopy in the last one. Only the other nine may vary freely.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.GroupoidLaws using (lUnit; cong-∙)
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool.Base using (Bool)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
  open import TwentyRelativeDomain using (P; coordinates; K)
  import ReflectedCoextension
  import TwentyFoldRead

  open ST using (∣_∣₂)

  private
    s = Sq⁺∙ 60 4
    abstract
      connected : isConnected 3 (typ (fiber∙ s))
      connected = connected-sigma 3 (isConnectedSubtr 3 58 (isConnectedEM {G' = ℤ/2} 60))
        (λ a → isConnectedPath 3 (isConnectedSubtr 4 61 (isConnectedEM {G' = ℤ/2} 64))
          (fst s a) _)

  module On (λ₆ : Bool) (X : Pointed₀) (o : Observations X (coordinates P3)) where
    open TwentyFoldRead.On λ₆ X o using (module C; read)

    module At {D : Pointed₀} (f : D →∙ C.B) where
      module A = Lift.Coordinates {L = coordinates P} C.adjusted f
        using (CoordinateZero; assemble-null; coordinate-null-type)
      v = C.m ∘∙ (C.p ∘∙ f)

      Output : (x : D →∙ K 60) → s ∘∙ x ≡ const∙ _ _ → Type₀
      Output x h = T.∥ Σ[ b ∈ (D →∙ C.next) ] (C.projection ∘∙ b ≡ f)
        × (∣ read ∘∙ b ∣₂ ≡ ∣ Lift.PointedLift.pointed-lift s x h ∣₂) ∥₁

      private
        reassociate : C.adjusted (9 , tt) ∘∙ f ≡ s ∘∙ v
        reassociate = ΣPathP (refl ,
          (λ i → snd (∘∙-assoc (s ∘∙ C.m) C.p f i))
          ∙ (λ i → snd (∘∙-assoc s C.m (C.p ∘∙ f) i)))

        module Given (h : s ∘∙ v ≡ const∙ _ _)
          (ns : (i : Fin 10) → A.coordinate-null-type i) where
          null : (i : Fin 10) → A.coordinate-null-type i
          null (9 , _) = reassociate ∙ h
          null i = ns i

          module W = Lift.PointedLift C.F.q f (A.assemble-null null) using (lift-square; pointed-lift)
          module V = Lift.PointedLift s v h using (pointed-lift)

          agree : ∣ read ∘∙ W.pointed-lift ∣₂ ≡ ∣ V.pointed-lift ∣₂
          agree = ReflectedCoextension.point connected (read ∘∙ W.pointed-lift) V.pointed-lift
            (funExt λ a → ΣPathP (refl ,
              cong-∙ (λ g → fst g a) reassociate h ∙ sym (lUnit (λ i → fst (h i) a))))

          result : Output v h
          result = T.∣ W.pointed-lift , W.lift-square , agree ∣₁

      abstract
        obtain : A.CoordinateZero → (x : D →∙ K 60) (h : s ∘∙ x ≡ const∙ _ _) →
          ∣ v ∣₂ ≡ ∣ x ∣₂ → Output x h
        obtain zero x h e = T.rec T.squash₁
          (λ p → subst (λ u → (k : s ∘∙ u ≡ const∙ _ _) → Output u k)
            p (λ k → T.rec T.squash₁ (Given.result k)
              (Lift.finite-choice A.coordinate-null-type (λ i → Iso.fun ST.PathIdTrunc₀Iso (zero i)))) h)
          (Iso.fun ST.PathIdTrunc₀Iso e)

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; _+ₕ∙_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import TwentyRelativeDomain using (coordinates; K; add; module On)
open import ThreeCellNormalized using (D; x; η₆₀; null₄)
open import ThreeCellLines using (module I; module U; top; first; first-cases; top-class)
open import ThreeCellVanishing using (above)
import HopfReader

open ST using (∣_∣₂)

private
  abstract
    cancel : {Y : Pointed₀} (d : ℕ) (u v : Y →∙ K d) (f : D →∙ Y) →
      ∣ u ∘∙ f ∣₂ ≡ ∣ v ∘∙ f ∣₂ → ∣ add d u v ∘∙ f ∣₂ ≡ 0ₕ∙ d
    cancel d u v f e = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)
      ∙ cong (∣ u ∘∙ f ∣₂ +ₕ∙_) (sym e) ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
        (funExt λ a → +ₖ≡id-ℤ/2 d (fst u (fst f a))))

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) (v : D →∙ X) where
  private module B = I.Product X using (B; p; q)
  f : D →∙ B.B
  f .fst a = fst v a , fst top a
  f .snd i = snd v i , snd top i

  left : B.p ∘∙ f ≡ v
  left = ΣPathP (refl , sym (rUnit (snd v)))

  right : B.q ∘∙ f ≡ top
  right = ΣPathP (refl , sym (rUnit (snd top)))

  module At (l : Bool) where
    module C = On l X o
    module A = TwentyFoldLift.On.At l X o f
    Good = ∣ C.sixth ∘∙ v ∣₂ ≡ 0ₕ∙ 61
    Output = A.Output x null₄

  module Given (sq : HopfReader.At.Detects 61 2 62 (suspMap 60 η₆₀))
    (base : ∣ o (5 , tt) ∘∙ v ∣₂ ≡ ∣ x ∣₂)
    (seven : ∣ o (7 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 63) where
    private
      module N = On false X o using (first; m; third)
      first-value : ∣ N.first ∘∙ v ∣₂ ≡ first
      first-value = cong ∣_∣₂ (∘∙-assoc (Sq⁺∙ 60 1) N.m v) ∙ cong (SqRed⁺ 60 1) base

      third-value : ∣ N.third ∘∙ v ∣₂ ≡ ∣ I.s ∘∙ top ∣₂
      third-value = cong ∣_∣₂ (∘∙-assoc (Sq⁺∙ 61 2) N.first v)
        ∙ cong (SqRed⁺ 61 2) first-value ∙ top-class sq

      restrict : {Y : Pointed₀} (u : X →∙ Y) → (u ∘∙ B.p) ∘∙ f ≡ u ∘∙ v
      restrict u = ∘∙-assoc u B.p f ∙ cong (u ∘∙_) left

      fifth : ∣ (N.third ∘∙ B.p) ∘∙ f ∣₂ ≡ ∣ (I.s ∘∙ B.q) ∘∙ f ∣₂
      fifth = cong ∣_∣₂ (restrict N.third) ∙ third-value
        ∙ cong ∣_∣₂ (sym (∘∙-assoc I.s B.q f ∙ cong (I.s ∘∙_) right))

    abstract
      choice : T.∥ Σ[ l ∈ Bool ] At.Good l ∥₁
      choice = T.map (λ
        { (inl z) → false , z
        ; (inr p) → true , cancel 61 (o (6 , tt)) N.first v (p ∙ sym first-value) })
        (first-cases ∣ o (6 , tt) ∘∙ v ∣₂)

    module For (l : Bool) (g : At.Good l) where
      open At l
      private
        null : A.A.CoordinateZero
        null (0 , _) = U.small 44 (13 , refl) _
        null (1 , _) = U.small 47 (10 , refl) _
        null (2 , _) = U.small 51 (6 , refl) _
        null (3 , _) = U.small 52 (5 , refl) _
        null (4 , _) = U.small 53 (4 , refl) _
        null (5 , _) = cancel 63 (C.third ∘∙ C.p) (I.s ∘∙ C.q) f fifth
        null (6 , _) = cong ∣_∣₂ (restrict C.sixth) ∙ g
        null (7 , _) = cong ∣_∣₂ (restrict (o (7 , tt))) ∙ seven
        null (8 , _) = above 62 (0 , refl) _
        null (9 , _) = above 62 (0 , refl) _

      abstract
        lift : Output
        lift = A.obtain null x null₄ (cong (λ w → ∣ C.m ∘∙ w ∣₂) left ∙ base)
