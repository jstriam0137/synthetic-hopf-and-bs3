{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativePair where

-- With the sixth coordinate fixed, comparing any two normalized
-- extensions yields a map into X₄. Its projected bottom is null,
-- and evaluating on γ computes the difference of the two values.

private module TwentyRelativeDescent where
  -- The two obstructions to lifting a map from D to the ordinary
  -- stage are the integral top coordinate and the tracked Sq⁴.

  private module TwentyRelativePaths where
    -- Path lifting for the triangular coordinate change, with the path
    -- at position five fixed. The new fifth column is deliberately omitted.

    open import Cubical.Foundations.Prelude
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (addIso)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)

    private module RelativeTrackChoice where
      -- Lift a path through addition of a varying summand. In a triangular
      -- change of coordinates the earlier path may already be fixed.
      open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv; congPathEquiv)
      open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
      open import Cubical.Foundations.Isomorphism using (isoToEquiv; Iso)
      open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)

      private
        plus : EM ℤ/2 61 → EM ℤ/2 60 → EM ℤ/2 61
        plus x a = Iso.fun (addIso {G = ℤ/2} 61 (fst (Sq⁺∙ 60 1) a)) x

      abstract
        solve : {A : Type₀} {x y w z : A} (p : x ≡ y) (q : w ≡ z) (r : x ≡ z) →
          Σ[ h ∈ (y ≡ w) ] p ∙ (h ∙ q) ≡ r
        solve p q r = invEq (compPathrEquiv q) (invEq (compPathlEquiv p) r) ,
          cong (p ∙_) (secEq (compPathrEquiv q) (invEq (compPathlEquiv p) r))
            ∙ secEq (compPathlEquiv p) r

        add-lift : {a b : EM ℤ/2 60} {x y : EM ℤ/2 61} (p : a ≡ b) (q : plus x a ≡ plus y b) →
          Σ[ h ∈ (x ≡ y) ] cong₂ plus h p ≡ q
        add-lift {a} {b} {x} {y} p q = invEq e q , secEq e q
          where
          e : (x ≡ y) ≃ (plus x a ≡ plus y b)
          e = congPathEquiv {A = λ _ → EM ℤ/2 61} {B = λ _ → EM ℤ/2 61} (λ i → isoToEquiv (addIso {G = ℤ/2} 61 (fst (Sq⁺∙ 60 1) (p i))))

    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Data.Bool.Base using (Bool; false; true)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import StableProfiles using (P3)
    open import TwentyRelativeSquare using (Spots)
    open RelativeTrackChoice using (solve; add-lift)
    import TwentyRelativeSquare as E
    import TwentyRelativeInclusion

    private
      module J = E.J
      module L = E.L
      ψ = E.With.ψ
      plus : EM ℤ/2 61 → EM ℤ/2 60 → EM ℤ/2 61
      plus x a = Iso.fun (addIso {G = ℤ/2} 61 (fst (Sq⁺∙ 60 1) a)) x

      Sixth : (l : Bool) (x y : typ J.L) (p : x (5 , tt) ≡ y (5 , tt))
        (q : fst (ψ l) x (6 , tt) ≡ fst (ψ l) y (6 , tt)) → Type₀
      Sixth l x y p q = Σ[ r ∈ (x (6 , tt) ≡ y (6 , tt)) ] ((h : x ≡ y) →
        cong (λ z → z (5 , tt)) h ≡ p → cong (λ z → z (6 , tt)) h ≡ r →
        cong (λ z → fst (ψ l) z (6 , tt)) h ≡ q)

      sixth : (l : Bool) (x y : typ J.L) (p : x (5 , tt) ≡ y (5 , tt))
        (q : fst (ψ l) x (6 , tt) ≡ fst (ψ l) y (6 , tt)) → Sixth l x y p q
      sixth false x y p q .fst = q
      sixth false x y p q .snd h _ t = t
      sixth true x y p q .fst = fst (add-lift {a = x (5 , tt)} {b = y (5 , tt)} {x = x (6 , tt)} {y = y (6 , tt)} p q)
      sixth true x y p q .snd h s t =
        (λ k i → plus (t k i) (s k i)) ∙ snd (add-lift {a = x (5 , tt)} {b = y (5 , tt)} {x = x (6 , tt)} {y = y (6 , tt)} p q)

    module On (l : Bool) (X : Pointed₀) (o : Spots P3 X) where
      open TwentyRelativeInclusion.On l X o using (module C; module G; module V; α; φ)
      module At (x : typ X) (p : fst C.m x ≡ 0ₖ 60)
        (t : fst C.F.q (fst C.j x) ≡ pt L.L)
        (u : fst (o (9 , tt)) x ≡ 0ₖ 65) (v : fst (o (10 , tt)) x ≡ 0ₖ 67) where
        private
          z = fst G.q x
          a : (k : L.Idx) → fst C.F.q (fst C.j x) k ≡ fst V.ψ z k
          a k i = α x i k
          b : (k : L.Idx) → fst V.ψ (pt J.L) k ≡ pt L.L k
          b k i = snd V.ψ i k
          desired : (k : L.Idx) → fst V.ψ z k ≡ fst V.ψ (pt J.L) k
          desired k = fst (solve (a k) (b k) (funExt⁻ t k))
          step = sixth l z (pt J.L) p (desired (6 , tt))

          tracks : (k : J.Idx) → z k ≡ pt J.L k
          tracks (0 , _) = desired (0 , tt)
          tracks (1 , _) = desired (1 , tt)
          tracks (2 , _) = desired (2 , tt)
          tracks (3 , _) = desired (3 , tt)
          tracks (4 , _) = desired (4 , tt)
          tracks (5 , _) = p
          tracks (6 , _) = fst step
          tracks (7 , _) = desired (7 , tt)
          tracks (8 , _) = desired (8 , tt)
          tracks (9 , _) = u
          tracks (10 , _) = v

        h : fst G.q x ≡ pt J.L
        h i k = tracks k i
        result : fst C.F.q (fst C.j x) ≡ pt L.L
        result = snd (fst φ (x , h))

        private
          project : (k : L.Idx) → funExt⁻ (cong (fst V.ψ) h) k ≡ desired k →
            funExt⁻ result k ≡ funExt⁻ t k
          project k e = cong (λ r → a k ∙ (r ∙ b k)) e ∙ snd (solve (a k) (b k) (funExt⁻ t k))

        compare : (e : funExt⁻ result (5 , tt) ≡ funExt⁻ t (5 , tt)) →
          cong (fst (Sq⁺∙ 60 4)) p ∙ snd (Sq⁺∙ 60 4) ≡ funExt⁻ t (9 , tt) →
          (k : L.Idx) → funExt⁻ result k ≡ funExt⁻ t k
        compare e s k@(0 , _) = project k refl
        compare e s k@(1 , _) = project k refl
        compare e s k@(2 , _) = project k refl
        compare e s k@(3 , _) = project k refl
        compare e s k@(4 , _) = project k refl
        compare e s k@(5 , _) = e
        compare e s k@(6 , _) = project k (snd step h refl refl)
        compare e s k@(7 , _) = project k refl
        compare e s k@(8 , _) = project k refl
        compare e s (9 , _) = sym (lUnit (cong (fst (Sq⁺∙ 60 4)) p ∙ b (9 , tt)))
          ∙ cong (cong (fst (Sq⁺∙ 60 4)) p ∙_) (sym (lUnit (snd (Sq⁺∙ 60 4)))) ∙ s

  private module UnpointedEMTracks where
    -- Comparing tracks pointwise introduces a free loop at the target.
    -- In positive degrees a vanishing reduced class also kills this loop.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit)
    open import Cubical.Data.Nat using (ℕ; suc)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using
      (isConnectedEM; EM≃ΩEM+1; EM→ΩEM+1-0ₖ)
    open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

    module At {D : Pointed₀} (G : AbGroup ℓ-zero) (k : ℕ)
      (gap : (x : coHomRed (suc k) G D) → x ≡ 0ₕ∙ (suc k)) where
      private
        n = suc k
        e = EM≃ΩEM+1 {G = G} n

      abstract
        null : (f : typ D → EM G n) → T.∥ ((a : typ D) → f a ≡ 0ₖ n) ∥₁
        null f = T.rec T.squash₁ (λ p → T.map (λ h a i → fst (h i) a)
          (Iso.fun ST.PathIdTrunc₀Iso (gap ST.∣ f , p ∣₂)))
          (inhabited (isConnectedPath 1 (isConnectedSubtr' k 2 (isConnectedEM {G' = G} n)) _ _))

        agree : (w : typ D → EM G (suc n)) (p q : (a : typ D) → w a ≡ 0ₖ (suc n)) →
          T.∥ ((a : typ D) → p a ≡ q a) ∥₁
        agree w p q = T.map (λ h a → rUnit (p a)
          ∙ cong (p a ∙_) (sym (sym (secEq e (sym (p a) ∙ q a))
            ∙ cong (fst e) (h a) ∙ EM→ΩEM+1-0ₖ n))
          ∙ assoc (p a) (sym (p a)) (q a)
          ∙ cong (_∙ q a) (rCancel (p a)) ∙ sym (lUnit (q a)))
          (null (λ a → invEq e (sym (p a) ∙ q a)))

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool.Base using (Bool)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat.Order using (<→≢)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
  open import StableProfiles using (P3)
  open import ThreeCellNormalized using (D)
  open import ThreeCellLines using (module U; module I)
  open import ThreeCellVanishing using (above)
  open import TwentyRelativeSquare using (Spots; module L; module J)
  import TwentyRelativeDomain
  open import SteenrodChains using (Profile)
  import TwentyRelativeInclusion

  import TwentyFoldRead
  import ReflectedCoextension

  import MooreEtaCone
  import BinaryCellRestriction
  open ST using (∣_∣₂)

  private
    module A = BinaryCellRestriction.At.Away 61 U.c 60 (<→≢ (0 , refl))
    module M = MooreEtaCone.Support
    module Gap = UnpointedEMTracks.At ℤ/2 61 (λ y → A.inject y
      (M.vanishes 60 (λ h → <→≢ (0 , refl) (sym h)) (λ h → <→≢ (1 , refl) (sym h)) _))
    module Nine = UnpointedEMTracks.At ℤ/2 64 (above 63 (1 , refl))
    module Ten = UnpointedEMTracks.At ℤ/2 66 (above 65 (3 , refl))

    layer : (R : Profile) → isConnected 4 (typ (TwentyRelativeSquare.Spaces.L R))
    layer R = finite-product-connected 4 (λ i → typ (V.factors i))
      (λ i → isConnectedSubtr' _ 4 (isConnectedEM {G' = ℤ/2} _))
      where module V = TwentyRelativeSquare.Spaces R

  module On (l : Bool) (X : Pointed₀) (o : Spots P3 X) (c : isConnected 3 (typ X)) where
    open TwentyRelativeInclusion.On l X o using (module C; module G; φ)
    open TwentyFoldRead.On l X o using (read)
    private
      s = Sq⁺∙ 60 4
      module PathChoice = TwentyRelativePaths.On l X o

      abstract
        ordinary : isConnected 3 (typ G.next)
        ordinary = connected-sigma 3 c (λ a → isConnectedPath 3 (layer P3) (fst G.q a) _)

        relative : isConnected 3 (typ C.next)
        relative = connected-sigma 3 (connected-sigma 3 c (λ _ → isConnectedSubtr 3 61 (isConnectedKn 62)))
          (λ a → isConnectedPath 3 (layer TwentyRelativeDomain.P) (fst C.F.q a) _)

      module Given (g : typ D → typ X) (p : (a : typ D) → fst C.m (g a) ≡ 0ₖ 60) where
        Test : (typ D → typ I.Z) → Type₀
        Test z = (t : (a : typ D) → fst C.F.q (g a , z a) ≡ pt L.L) →
          ((a : typ D) → cong (fst s) (p a) ∙ snd s ≡ funExt⁻ (t a) (9 , tt)) →
          T.∥ Σ[ y ∈ (typ D → typ G.next) ]
            ((a : typ D) → fst φ (y a) ≡ ((g a , z a) , t a)) ∥₁

        module At (t : (a : typ D) → fst C.F.q (fst C.j (g a)) ≡ pt L.L)
          (e : (a : typ D) → cong (fst s) (p a) ∙ snd s ≡ funExt⁻ (t a) (9 , tt))
          (u : (a : typ D) → fst (o (9 , tt)) (g a) ≡ 0ₖ 65)
          (v : (a : typ D) → fst (o (10 , tt)) (g a) ≡ 0ₖ 67) where
          module W (a : typ D) = PathChoice.At (g a) (p a) (t a) (u a) (v a)
          y : typ D → typ G.next
          y a = g a , W.h a

          result : T.∥ Σ[ w ∈ (typ D → typ G.next) ]
            ((a : typ D) → fst φ (w a) ≡ (fst C.j (g a) , t a)) ∥₁
          result = T.map (λ h → y , λ a i → fst C.j (g a) ,
            (λ j k → W.compare a (h a) (e a) k i j))
            (Gap.agree (λ a → fst C.F.q (fst C.j (g a)) (5 , tt))
              (λ a → funExt⁻ (W.result a) (5 , tt)) (λ a → funExt⁻ (t a) (5 , tt)))

        abstract
          obtain : Test (λ _ → pt I.Z)
          obtain t e = T.rec2 T.squash₁ (At.result t e)
            (Nine.null (λ a → fst (o (9 , tt)) (g a))) (Ten.null (λ a → fst (o (10 , tt)) (g a)))

      Output : (D →∙ C.next) → Type₀
      Output δ = T.∥ Σ[ y ∈ (D →∙ G.next) ] ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂ ∥₁

      module Along (δ : D →∙ C.next)
        (n : read ∘∙ δ ≡ const∙ _ _)
        (k : C.q ∘∙ (C.projection ∘∙ δ) ≡ const∙ _ _) where
        g : typ D → typ X
        g a = fst (fst (fst δ a))
        p : (a : typ D) → fst C.m (g a) ≡ 0ₖ 60
        p a i = fst (fst (n i) a)
        t : (a : typ D) → fst C.F.q (fst (fst δ a)) ≡ pt L.L
        t a = snd (fst δ a)

        match : (a : typ D) → cong (fst s) (p a) ∙ snd s ≡ funExt⁻ (t a) (9 , tt)
        match a = cong fst (compPath-unique (cong (fst s) (p a)) (snd s) refl
          (_ , compPath-filler' (cong (fst s) (p a)) (snd s))
          (_ , λ i → snd (fst (n (~ i)) a)))

        abstract
          promote : Output δ
          promote = T.rec T.squash₁ (λ { (w , eq) → T.map
            (λ e → (w , e) , ReflectedCoextension.point relative (φ ∘∙ (w , e)) δ (funExt eq))
            (inhabited (isConnectedPath 1 (isConnectedSubtr 2 1 ordinary) (w (pt D)) (pt G.next))) })
            (subst (Given.Test g p) (λ i → fst (k (~ i))) (Given.obtain g p) t match)

    abstract
      lift : (δ : D →∙ C.next) →
        ∣ read ∘∙ δ ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
        ∣ C.q ∘∙ (C.projection ∘∙ δ) ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
        T.∥ Σ[ y ∈ (D →∙ G.next) ] ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂ ∥₁
      lift δ a b = T.rec2 T.squash₁ (Along.promote δ)
        (Iso.fun ST.PathIdTrunc₀Iso a) (Iso.fun ST.PathIdTrunc₀Iso b)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableTower using (T₁₂; x₃)
open import TwentyChosenGamma using (D; bottom; γ)
open import ThreeCellNormalized using (x; null₄)
open import KappaNuSquare using (X; κν²; period)
open import TwentyChosenHalf using (half; double)
open import TwentyNormalize using (orient)
import DifferenceOfHalves
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
import StableTimeline
import TwentyMarkedGamma
import TwentyRelativeInputs

import TwentyRelativeLift
import RelativeThreeCellDifference
import FourteenDepth
import KappaNuStable
open ST using (∣_∣₂)

module Over (t : T₁₂) (l : Bool) where
  open StableTimeline.Over t using (o₃; X₃; X₄; t₃; module B₀; module B₁; module B₂)
  open TwentyMarkedGamma.Over t using (value; down; Oriented; bottom-hit)
  open FourteenDepth.Over t KappaNuStable.odd using (f₃; f₄)
  open KappaNuSquare.Over t using () renaming (f₃ to f₃′; f₄ to f₄′)

  private
    c : isConnected 44 (typ X₃)
    c = fst (fst (snd (snd (x₃ t₃))))
    module K = GroupStr (snd X)
    module H = DifferenceOfHalves.At X (π'-comm 64 {A = S₊∙ 46}) κν² half period double orient
    module V = RelativeThreeCellDifference.On l X₃ o₃ c
    module N = TwentyRelativeDescent.On l X₃ o₃ (isConnectedSubtr 3 41 c)
    module R (b : Oriented) = TwentyRelativeLift.Over X₃ o₃ (fst b)
    target : D →∙ fiber∙ (Sq⁺∙ 60 4)
    target = PointedLift.pointed-lift (Sq⁺∙ 60 4) x null₄

  open V public using (module C; read; φ)
  open TwentyRelativeInputs.Over t l public using (module One; Good; choose)

  module For (b b′ : Oriented) (u : Good b) (u′ : Good b′) where
    record Lifted (a : D →∙ fiber∙ (Sq⁺∙ 60 4)) : Type₀ where
      field
        first second : D →∙ C.next
        p : C.projection ∘∙ first ≡ R.f b
        q : C.projection ∘∙ second ≡ R.f b′
        fold : ∣ read ∘∙ first ∣₂ ≡ ∣ a ∣₂
        fold′ : ∣ read ∘∙ second ∣₂ ≡ ∣ a ∣₂
        δ : D →∙ C.next
        diff : V.Pair.A.Difference first second δ
        read-zero : ∣ read ∘∙ δ ∣₂ ≡ ∣ const∙ _ _ ∣₂
        integral-zero : ∣ C.q ∘∙ (C.projection ∘∙ δ) ∣₂ ≡ ∣ const∙ _ _ ∣₂
        y : D →∙ X₄
        lifted : ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂
        bottom-zero : fst f₄ ∣ y ∘∙ bottom ∣₂ ≡ 1π' 60
        evaluate : fst f₄′ (fst (π'∘∙Hom 65 y) γ) ≡ value (fst b) K.· K.inv (value (fst b′))

    Witness = Lifted target
    module Witness (w : Witness) where
      open Lifted w public

    private
      module Pair (v w : D →∙ C.next) (p : C.projection ∘∙ v ≡ R.f b)
        (q : C.projection ∘∙ w ≡ R.f b′) (f : ∣ read ∘∙ v ∣₂ ≡ ∣ target ∣₂)
        (g : ∣ read ∘∙ w ∣₂ ≡ ∣ target ∣₂) where
        module M = V.Pair v w

        abstract
          equal : ∣ C.q ∘∙ (C.projection ∘∙ v) ∣₂ ≡ ∣ C.q ∘∙ (C.projection ∘∙ w) ∣₂
          equal = cong ∣_∣₂ (cong (C.q ∘∙_) p ∙ R.right b
            ∙ sym (cong (C.q ∘∙_) q ∙ R.right b′))

          first : V.j ∘∙ v ≡ fst b
          first = ∘∙-assoc C.p C.projection v ∙ cong (C.p ∘∙_) p ∙ R.left b

          second : V.j ∘∙ w ≡ fst b′
          second = ∘∙-assoc C.p C.projection w ∙ cong (C.p ∘∙_) q ∙ R.left b′

        module Along (z : M.Data) where
          open M.Data z using (δ; diff; y; path)
          module I = M.Result.Images.Through z (fst b) (fst b′) first second f₃ f₃′

          witness : Witness
          witness = record
            { first = v ; second = w ; p = p ; q = q ; fold = f ; fold′ = g
            ; δ = δ ; diff = diff ; read-zero = M.Data.first z ; integral-zero = M.Data.second z
            ; y = y ; lifted = path
            ; bottom-zero = I.together ∣ bottom ∣₂ (One.bottom-value b ∙ sym (One.bottom-value b′))
            ; evaluate = I.difference γ ∙ cong₂ K._·_ (One.evaluation b) (cong K.inv (One.evaluation b′)) }

        abstract
          obtain : T.∥ Σ[ z ∈ Witness ] (Witness.first z ≡ v) × (Witness.second z ≡ w) ∥₁
          obtain = T.map (λ c → Along.witness c , refl , refl) (M.Given.obtain (f ∙ sym g) equal N.lift)

    image : Witness → fst X
    image z = fst f₄′ (fst (π'∘∙Hom 65 (Witness.y z)) γ)

    abstract
      compare : (v w : D →∙ C.next) → C.projection ∘∙ v ≡ R.f b → C.projection ∘∙ w ≡ R.f b′ →
        ∣ read ∘∙ v ∣₂ ≡ ∣ target ∣₂ → ∣ read ∘∙ w ∣₂ ≡ ∣ target ∣₂ →
        T.∥ Σ[ z ∈ Witness ] (Witness.first z ≡ v) × (Witness.second z ≡ w) ∥₁
      compare = Pair.obtain

      exists : T.∥ Witness ∥₁
      exists = T.rec2 T.squash₁ (λ { (v , p , f) (w , q , g) → T.map fst (compare v w p q f g) })
        (One.exists b u) (One.exists b′ u′)

      separate : (z : Witness) → ¬ (image z ≡ κν²) → image z ≡ 1π' 66
      separate z = H.separate (value (fst b)) (value (fst b′)) (image z)
        (snd (snd b) ∙ sym (snd (snd b′))) (Witness.evaluate z)

      equal : (z : Witness) → ¬ (image z ≡ κν²) → value (fst b) ≡ value (fst b′)
      equal z a = H.equal (value (fst b)) (value (fst b′)) (image z)
        (Witness.evaluate z) (separate z a)
