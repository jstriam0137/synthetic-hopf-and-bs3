{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadMoore where

-- The Whitehead square of S¹⁹ kills an extension of η if it
-- desuspends three times and kills the first stem on its source.
-- This argument needs an involution in π₄(S³) but no chosen track.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T

private module MooreLoopTest where
  -- Interpret a loop of pointed maps on a sphere as a class on the
  -- next sphere. A nontrivial projected loop of order two gives a
  -- Moore lift, with its bottom restriction detected by the projection.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
  open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection)
  open import HigherStems.TodaNullVariation using (module Adjunct; module Post)
  open import TodaTranslation using (module Adjunction)
  open import LoopFibreClasses using (null)
  open import FibreInvolution using (module At)
  import LowMoore
  open S using (∣_∣₂)

  private
    abstract
      cancel : {X : Type₀} {x y : X} (p : x ≡ y) (z : x ≡ x) →
        sym p ∙ z ∙ p ≡ refl → z ≡ refl
      cancel p z t = sym (compPathr-cancel (sym p) z)
        ∙ cong (_∙ sym p) (sym (compPathl-cancel p (z ∙ p)) ∙ cong (p ∙_) t ∙ sym (rUnit p))
        ∙ rCancel p

  module Act (A : Pointed₀) {B C : Pointed₀} (f : B →∙ C) where
    private
      module V = Adjunct A B using (map)
      module W = Adjunct A C using (null-loop)
      module P = Post A f using (loop; natural)
      e = snd (post∘∙ A f)
    abstract
      read : (p : const∙ A B ≡ const∙ A B) →
        ∣ f ∘∙ V.map p ∣₂ ≡ ∣ const∙ _ _ ∣₂ → T.∥ cong (f ∘∙_) p ≡ refl ∥₁
      read p h = T.map (cancel e (cong (f ∘∙_) p))
        (W.null-loop (P.loop p) (sym (cong ∣_∣₂ (P.natural p)) ∙ h))

  module Via (n : ℕ) {B C : Pointed₀} (f : B →∙ C) where
    private
      A = S₊∙ (suc n)
      F = fiber∙ f
      pr = projection f
      module V = Adjunct A F using (map; unit)
      module H = GroupStr (snd (π'Gr (suc n) F))
      module E = Act A pr using (read)
      module L = At {A} f using (Goal)
    module M = LowMoore.Space (suc n) 2 using (module Into; M; bottom; degree)

    Result = Σ[ b ∈ (M.M →∙ B) ] (¬ (∣ b ∘∙ M.bottom ∣₂ ≡ ∣ const∙ _ _ ∣₂))
      × (f ∘∙ b ≡ const∙ _ _)

    module Given (v : L.Goal) where
      private
        p = fst v
        a = V.map p

      abstract
        live : ¬ (∣ pr ∘∙ a ∣₂ ≡ ∣ const∙ _ _ ∣₂)
        live t = T.rec isProp⊥ (snd (snd v)) (E.read p t)

        twice : a ∘∙ M.degree ≡ const∙ _ _ → Result
        twice h = pr ∘∙ e , (λ t → live (cong ∣_∣₂
          (cong (pr ∘∙_) (sym (M.Into.restriction F a h)) ∙ sym (∘∙-assoc pr e M.bottom)) ∙ t)) ,
          sym (∘∙-assoc f pr e) ∙ cong (_∘∙ e) (null f) ∙ constantPointed≡ _ refl
          where
          e : M.M →∙ F
          e = M.Into.extension F a h

        extend : T.∥ Result ∥₁
        extend = T.map twice (Iso.fun S.PathIdTrunc₀Iso
          (M.Into.action F a ∙ cong (∣ a ∣₂ H.·_) (H.·IdR ∣ a ∣₂)
            ∙ cong ∣_∣₂ (sym (Adjunction.product A F p p) ∙ cong V.map (fst (snd v)) ∙ V.unit)))

private module SuspendedFamily where
  -- A loop of self-maps of a sphere of dimension at least three
  -- stays nontrivial under every ordinary suspension. Work directly
  -- on mapping spaces so that parameters and homotopies are retained.
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; ∸+; +-comm)
  import Cubical.Data.Empty
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙; ptSn)
  open import Cubical.HITs.Susp using (suspFun∙; suspFunConst)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
  open import SuspendedClasses using (normalize)

  End : ℕ → Type₀
  End n = S₊∙ (3 + n) →∙ S₊∙ (3 + n)

  step : (n : ℕ) → End n → End (suc n)
  step n x = suspFun∙ (fst x)

  abstract
    connected : (n : ℕ) → isConnectedFun 3 (step n)
    connected n = isConnectedFun≤ 3 (3 + n) (step n) (n , +-comm n 3)
      (subst (isConnectedFun (3 + n)) (sym (funExt (normalize (2 + n))))
        (subst (λ j → isConnectedFun j (suspMap {A = S₊∙ (3 + n)} (2 + n)))
          (∸+ (3 + n) (2 + n)) (isConnectedSuspMap (2 + n) (2 + n))))

  many : (n k : ℕ) → End n → End (suc k + n)
  many n zero = step n
  many n (suc k) x = step (suc k + n) (many n k x)

  abstract
    high : (n k : ℕ) → isConnectedFun 3 (many n k)
    high n zero = connected n
    high n (suc k) = isConnectedComp (step (suc k + n)) (many n k) 3
      (connected (suc k + n)) (high n k)

    base : (n k : ℕ) → many n k (const∙ _ _) ≡ const∙ _ _
    base n zero = ΣPathP (suspFunConst (ptSn (3 + n)) , refl)
    base n (suc k) = cong (step (suc k + n)) (base n k) ∙ base (suc k + n) zero

    live : (n k : ℕ) {x : End n} (p : x ≡ x) → ¬ (p ≡ refl) → ¬ (cong (many n k) p ≡ refl)
    live n k p v e = T.rec Cubical.Data.Empty.isProp⊥ (λ r → v (fst r))
      (isConnectedSuc→isSurjection (isConnectedCong 1 (cong (many n k))
        (isConnectedCong 2 (many n k) (high n k)) {p} {refl}) e)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import HigherStems.TodaNullVariation using (module Adjunct)
open import SuspensionSmash using (module On)
open SuspendedFamily using (End; many; live; base)
open import InvolutiveFamily using (module Family; line; b; M; period)
open import WhiteheadQuadratic using (W; module OnThree)

import FibreInvolution
open S using (∣_∣₂)

module L = MooreLoopTest.Via 36 W
A = S₊∙ 37
B = S₊∙ 19
C = S₊∙ 3
u : End 0
u = const∙ _ _
pre : End 0 → End 34
pre = many 0 33
post : End 34 → A →∙ B
post v = W ∘∙ v
Step = Σ[ p ∈ u ≡ u ] (p ∙ p ≡ refl) × (¬ (p ≡ refl))

module Given (g : S₊∙ 34 →∙ S₊∙ 16) (e : W ≡ On.rise g 2)
  (zero : (v : S₊∙ 38 →∙ A) → ∣ W ∘∙ v ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
  private
    module V = Adjunct A A using (map)
    module Z = MooreLoopTest.Act A W using (read)
    module K = FibreInvolution.At {A} W using (module From; Goal)
    valid : End 34 → Type₀
    valid v = (s : v ≡ v) → T.∥ cong post s ≡ refl ∥₁

    abstract
      vanishes : valid (pre u)
      vanishes = subst valid (sym (base 0 33)) (λ s → Z.read s (zero (V.map s)))

      start : post (pre u) ≡ const∙ _ _
      start = cong post (base 0 33) ∙ snd (post∘∙ A W)

  module At (s : Step) where
    private
      p = fst s
      module R = Family p (fst (snd s)) using (module Pair; run)
      a : M → End 34
      a z = pre (R.run z)

      module Lifted (dies : cong post (cong pre p) ≡ refl) where
        abstract
          square : (z : M) → W ∘∙ (a z ∘∙ a z) ≡ const∙ _ _
          square z = constantPointed≡ _ (funExt λ y →
            R.Pair.null (λ x → post (pre x)) (λ x → fst (pre x) y)
              (cong (λ t → fst t y) (base 0 33)) start dies z)

          single : (z : M) → post (a z) ≡ const∙ _ _
          single z = OnThree.Descent.linear (R.run z) g e (square z)

        module D = K.From b a (base 0 33) single using (transfer)

        cycle : K.Goal
        cycle = D.transfer line period (live 0 33 p (snd (snd s)))
    abstract
      extension : T.∥ L.Result ∥₁
      extension = T.rec T.squash₁ (λ d → L.Given.extend (Lifted.cycle d)) (vanishes (cong pre p))
