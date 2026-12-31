{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeWidePath where

-- The low comparison path on the calibrated fibre, retaining the
-- chosen component over the marked quaternionic projection. For each
-- match p the auxiliary path has a preferred component. Changing p
-- acts by conjugation through pipe.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module ProbeCalibratedMove where
  -- Split the comparison track into its prescribed low part, the
  -- comparison of loop representatives, and the marked cone track.

  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)

  private module ProbeTrackConjugation where
    -- Difference of two paths with common initial and terminal segments.

    open import Cubical.Foundations.GroupoidLaws using (cong-∙; symDistr; assoc; lUnit; rCancel)
    private
      abstract
        identity : {V : Type} {x y z w : V} (u : x ≡ y) (v t : y ≡ z) (r : z ≡ w) →
          (u ∙ v ∙ r) ∙ sym (u ∙ t ∙ r) ≡ u ∙ (v ∙ sym t) ∙ sym u
        identity u v t r =
          cong ((u ∙ v ∙ r) ∙_) (symDistr u (t ∙ r) ∙ cong (_∙ sym u) (symDistr t r))
          ∙ sym (assoc u (v ∙ r) ((sym r ∙ sym t) ∙ sym u))
          ∙ cong (u ∙_) (assoc (v ∙ r) (sym r ∙ sym t) (sym u)
            ∙ cong (_∙ sym u) (sym (assoc v r (sym r ∙ sym t))
              ∙ cong (v ∙_) (assoc r (sym r) (sym t)
                ∙ cong (_∙ sym t) (rCancel r) ∙ sym (lUnit (sym t)))))

    module On {X A : Type} {x y : A} {u v : X} (f : A → X) (p : u ≡ f x) where
      route : x ≡ y → f y ≡ v → u ≡ v
      route m t = p ∙ cong f m ∙ t

      abstract
        change : (m n : x ≡ y) (t : f y ≡ v) →
          route m t ∙ sym (route n t) ≡ p ∙ cong f (m ∙ sym n) ∙ sym p
        change m n t = identity p (cong f m) (cong f n) t
          ∙ cong (λ z → p ∙ z ∙ sym p) (sym (cong-∙ f m (sym n)))

        fixed : (m : x ≡ y) (s t : f y ≡ v) → T.∥ s ≡ t ∥₁ →
          ∣ route m s ∣₂ ≡ ∣ route m t ∣₂
        fixed m s t = T.rec (squash₂ _ _) (cong (λ z → ∣ route m z ∣₂))

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import MarkedHighNull using (B)
  open import MarkedSecondLayer using (L; O)
  open import MarkedAdjointBoundary using (Σ₊)
  open import TowerProbe using (G)
  open import MarkedProbeRows using (target; module A)
  module T₀ = ProbeTrackConjugation using (module On)
  import ProbeTailAlignment
  import ProbeLineEndpoint

  module Given {X F : Pointed₀} (q : X →∙ F) (v : Σ₊ (Σ₊ B) →∙ F)
    (z : fiber∙ q →∙ L) (o : fiber∙ z →∙ O) (c : isConnected 4 (typ (fiber∙ z))) where
    private module E = ProbeLineEndpoint.Given q v z o c
    open E public using (β; Matching; Coherence; possible; module N)
    k = N.letter ∘∙ A.high

    Match = target ≡ N.line

    module At {W U : Pointed₀} (p : U →∙ G) (r : W →∙ U) (l : W →∙ B)
      (h : ProbeTailAlignment.On.Match (p ∘∙ r) l) where
      module F₀ = ProbeTailAlignment.On (p ∘∙ r) l using (split; tail)
      open F₀ public using (tail)
      private module R = E.At tail l using (finish; pipe; unique)
      open R public using (pipe; finish)
      start = (k ∘∙ p) ∘∙ r
      end = β ∘∙ tail

      abstract
        begin : start ≡ pipe target
        begin = ∘∙-assoc k p r ∙ ∘∙-assoc N.letter A.high (p ∘∙ r) ∙ cong (N.letter ∘∙_) (F₀.split h)

      private module R₀ = T₀.On {x = target} {y = N.line} {u = start} {v = end} pipe begin

      chosen : Match → (a : Matching) → Coherence a → start ≡ end
      chosen m a t = R₀.route m (finish a t)

      abstract
        fixed : (m : Match) → (a b : Matching) (s : Coherence a) (t : Coherence b) →
          T.∥ a ≡ b ∥₁ → ∣ chosen m a s ∣₂ ≡ ∣ chosen m b t ∣₂
        fixed m a b s t h = R₀.fixed m (finish a s) (finish b t) (R.unique a b s t h)

        turn : (m n : Match) (a : Matching) (s : Coherence a) →
          chosen m a s ∙ sym (chosen n a s) ≡ begin ∙ cong pipe (m ∙ sym n) ∙ sym begin
        turn m n a s = R₀.change m n (finish a s)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂)
open import StableTower using (T₁₂; x₃)
open import PointwiseProbeNull using (module P)
open import ProbeWideMark using (to-U)
open import ProbeHighResidual using (Tail)
open import ProbeWideTail using (line; tail; rows)

import MarkedDoubleLoopFamily as Family
import MarkedDoubleComparison
import MarkedLowStage
import StableTimeline

module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₃; X₂; X₃; o₃; module B₀; module B₁; module B₂; module D₀)
  module M = MarkedDoubleComparison.Over t
  open M public using (Match; Chosen; obtain)
  module Low = MarkedLowStage.Over X₃ o₃
  private
    c₃ : isConnected 4 (typ X₃)
    c₃ = isConnectedSubtr 4 40 (fst (fst (snd (snd (x₃ t₃)))))

    module D = ProbeCalibratedMove.Given B₁.S.q Family.v B₂.S.q Low.low c₃
      using (module At; Coherence; Matching; k; possible; β)
    module A = D.At P.project to-U line rows using (begin; chosen; fixed; pipe; turn)

    marked : M.N.Marked → D.Matching
    marked a = fst a , fst (snd a)

    abstract
      same : (a b : M.N.Marked) → T.∥ marked a ≡ marked b ∥₁
      same (v , e , p) (w , f , q) = M.N.J.same (v , e) (w , f)
        (isInjective→isMono (B₀.proj 48) (D₀.vacant 48 tt) {x = ∣ v ∣₂} {y = ∣ w ∣₂}
          (cong ∣_∣₂ (p ∙ sym q)))

  open D public using (β)
  open A public using (begin; pipe)
  k = D.k ∘∙ P.project
  Comparison = k ∘∙ to-U ≡ β ∘∙ tail

  Data = Σ[ a ∈ M.N.Marked ] D.Coherence (marked a)

  abstract
    base : (a : typ Tail) → fst B₂.S.projection (fst (fst β a)) ≡ pt X₂
    base a = refl

    exists : T.∥ Data ∥₁
    exists = T.rec T.squash₁ (λ a → T.map (a ,_) (D.possible (marked a))) M.N.exists

    path : Match → Data → Comparison
    path m a = A.chosen m (marked (fst a)) (snd a)

    fixed : (m : Match) → (a b : Data) → ∣ path m a ∣₂ ≡ ∣ path m b ∣₂
    fixed m a b = A.fixed m (marked (fst a)) (marked (fst b)) (snd a) (snd b) (same (fst a) (fst b))

    turn : (m n : Match) → (a : Data) →
      path m a ∙ sym (path n a) ≡ begin ∙ cong pipe (m ∙ sym n) ∙ sym begin
    turn m n a = A.turn m n (marked (fst a)) (snd a)

  component : Match → ∥ Comparison ∥₂
  component m = T.rec→Set squash₂ (λ d → ∣ path m d ∣₂) (fixed m) exists

  abstract
    agrees : (m : Match) (d : Data) → component m ≡ ∣ path m d ∣₂
    agrees m d = cong (T.rec→Set squash₂ (λ d → ∣ path m d ∣₂) (fixed m))
      (T.squash₁ exists T.∣ d ∣₁)
