{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsAdvance where

-- Turn a verified contraction into a new geometric Adams stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; Bool→Type×)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using
  (IsGroupHom; isSurjective; isInjective; isInIm; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsStage
open import AdamsTerms using (H)
open import FreeSteenrodLayer using (module Layer)
import AdamsContraction as Chain
import AdamsObservation as Obs
open IsGroupHom

module Certificate (D : ℕ) (A P Q : Profile) (d r : Rows) (h k : Matrix) where
  module M = Step A P Q d r h k
  Complete : Type
  Complete = (u : ℕ) → 0 < u → u ≤ D → (t : Key) → Basic P u t → True (M.test t)
  Cycles : Type
  Cycles = True (underBound (count Q) M.cycle)

  grades : Cycles → (i : ℕ) → i < count Q → True (all (good P (shift Q i)) (r i))
  grades c i v = fst (Bool→Type× (all (good P (shift Q i)) (r i))
    (isEmpty (parity (apply (column d) (r i)))) (entries _ M.cycle c i v))

  zeroes : Cycles → (i : ℕ) → i < count Q → True (isEmpty (parity (apply (column d) (r i))))
  zeroes c i v = snd (Bool→Type× (all (good P (shift Q i)) (r i))
    (isEmpty (parity (apply (column d) (r i)))) (entries _ M.cycle c i v))

  by-check : check P D M.test ≡ true → Complete
  by-check p u _ = covers P D M.test (holds p) u

module Advance (D : ℕ) (A P Q : Profile) (d r : Rows) (h k : Matrix)
  (indices : True (Tests.degrees Q D))
  (cycles : Certificate.Cycles D A P Q d r h k)
  (test : Certificate.Complete D A P Q d r h k)
  (b : ℕ) (before : Window (2 + b) D) (here : Window (suc b) D) (after : Window b D)
  (X : Pointed₀) (o : Spots P (suc b) X) (ready : State.Ready P (suc b) X o D)
  (presented : State.From.Presented P (suc b) X o A d D) where
  private
    module C = Certificate D A P Q d r h k using (grades; zeroes)
    module V = Layer A (2 + b) using (module AtDegree; strand)
    module W = Layer P (suc b) using (module AtDegree; L; expression; strand)
    module Z = Layer Q b using (module AtDegree; L; strand)
    module S = State P (suc b) X o using (module From; read)
    graded = C.grades cycles
    low = Tests.low Q D indices
    high = Tests.high Q D indices
  module B = Obs.Build b D after P Q r indices graded X o ready

  abstract
    closed : B.Cycles
    closed (i , v) = let a = <ᵗ→< {n = i} {m = count Q} v
                         t = presented (shift Q i) (low i a) (high i a)
                     in snd (snd (snd t) (W.expression (shift Q i) (r i)))
        (Chain.Maps.cycle (W.strand (shift Q i)) (V.strand (shift Q i)) d (fst t) (fst (snd t))
          (r i) (graded i a) (C.zeroes cycles i a))

    exists : T.∥ B.Realization ∥₁
    exists = B.realize closed

  module At (v : B.Realization) where
    module L = B.Chosen v
    module N = State Q b B.Y L.observations
    abstract
      exact : (u : ℕ) (a : u ≤ D) (x : fst (H W.L (2 + (b + u)))) →
        isInKer (S.read u) x → isInIm (L.M.map u a) x
      exact zero a x p = T.∣ 0ₕ∙ _ , pres1 (snd (L.M.map zero a))
        ∙ sym (snd (snd (snd ready)) x p) ∣₁
      exact (suc j) a x p = T.∣ Tactic.preimage x (fst (snd (snd t) x) p) ∣₁
        where
        u : ℕ
        u = suc j
        t : Σ[ g ∈ S.From.Arrow A d u ] S.From.Compared A d u g
        t = presented u zero-<suc a
        module VA = V.AtDegree.InRange u (sub before u a)
        module WA = W.AtDegree.InRange u (sub here u a)
        module Tactic = Chain.Exact (V.strand u) (W.strand u) (Z.strand u) d r h k
          (fst t) (L.M.map u a) (fst (snd t)) (L.Real.realizes u a)
          VA.extend WA.generate WA.extend (test u zero-<suc a)

      full : (u : ℕ) → u ≤ D → isSurjective (N.read u)
      full u a = L.pull-onto u a (exact u a)

      bottom : isInjective (N.read zero)
      bottom x _ = Z.AtDegree.InRange.generate zero (sub after zero zero-≤)
        (λ z → z ≡ 0ₕ∙ _) (λ _ → ST.squash₂ _ _) refl
        (λ x y p q → cong₂ G._+_ p q ∙ G.+IdL _)
        (λ { (i # w) ((t , e) , a) → Empty.rec (¬-<-zero
          (subst (0 <_) e (<≤-trans (low i t) ≤SumLeft))) }) x
        where module G = AbGroupStr (snd (H Z.L (suc b + zero)))

      complete : N.Ready D
      complete = B.connected , B.finite , full , bottom
