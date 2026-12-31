{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeUpperVariation where

-- The first four readings depend only on the integral base and
-- the first five tracks. The last reading does so modulo Sq¹.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module ProbeFiveChanges where
  -- If the lower five tracks agree over a base homotopy, the change
  -- upstairs is represented by five independent loop coordinates.
  open import Cubical.Data.Fin using (Fin)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-zero)
  open import TwentyRelativeDomain using (P; K)

  open import ProbeUpperAlignment using (L; d)
  import ProbeUpperAlignment
  import ProbeUpperTurns
  import ProbeNinthAction

  module Compare {B : Pointed₀} (q : B →∙ L) where
    module A = ProbeUpperAlignment.On q using (Y; module Compare)
    open A using (Y)
    open ProbeNinthAction.On q using (Core)
    open ProbeUpperTurns.Compare q using (rotate)
    module At-map {X : Pointed₀} (g g′ : X →∙ Y) (p : (x : typ X) → Core (fst g x) (fst g′ x)) where
      module D (x : typ X) = A.Compare ProbeNinthAction.Early (fst g x) (fst g′ x) (p x)
        using (turn; reads; quiet; shift-path)
      Root : (i : Fin 10) → Type
      Root i = D.turn (pt X) i ≡ pt (K (d i))
      Pick = Root (5 , tt) × Root (6 , tt) × Root (7 , tt) × Root (8 , tt) × Root (9 , tt)
      private
        abstract
          root : (i : Fin 10) → isConnected 2 (typ (K (d i))) → T.∥ Root i ∥₁
          root i c = Tr.rec {n = 1} T.squash₁ (λ a → T.∣ a ∣₁)
            (fst (isConnectedPath 1 c (D.turn (pt X) i) (pt (K (d i)))))
      abstract
        exists : T.∥ Pick ∥₁
        exists = T.map2 _,_ (root (5 , tt) (isConnectedSubtr 2 61 (isConnectedEM 62))) (T.map2 _,_ (root (6 , tt) (isConnectedSubtr 2 59 (isConnectedEM 60)))
          (T.map2 _,_ (root (7 , tt) (isConnectedSubtr 2 61 (isConnectedEM 62))) (T.map2 _,_ (root (8 , tt) (isConnectedSubtr 2 62 (isConnectedEM 63))) (root (9 , tt) (isConnectedSubtr 2 62 (isConnectedEM 63))))))

      module Chosen (pick : Pick) where
        a : X →∙ K 62
        a = (λ x → D.turn x (5 , tt)) , fst pick
        b : X →∙ K 60
        b = (λ x → D.turn x (6 , tt)) , fst (snd pick)
        c : X →∙ K 62
        c = (λ x → D.turn x (7 , tt)) , fst (snd (snd pick))
        d₀ : X →∙ K 63
        d₀ = (λ x → D.turn x (8 , tt)) , fst (snd (snd (snd pick)))
        e : X →∙ K 63
        e = (λ x → D.turn x (9 , tt)) , snd (snd (snd (snd pick)))
        module F = ProbeUpperTurns.Full X a b c d₀ e

        abstract
          turns : (x : typ X) → rotate (fst g x) (F.loop x) ≡ fst g′ x
          turns x = D.shift-path x (F.loop x) λ where
            (0 , tt) → F.reads x (0 , tt) ∙ cup-loop-zero 45 ∙ D.quiet x (0 , tt) tt
            (1 , tt) → F.reads x (1 , tt) ∙ cup-loop-zero 48 ∙ D.quiet x (1 , tt) tt
            (2 , tt) → F.reads x (2 , tt) ∙ cup-loop-zero 52 ∙ D.quiet x (2 , tt) tt
            (3 , tt) → F.reads x (3 , tt) ∙ cup-loop-zero 53 ∙ D.quiet x (3 , tt) tt
            (4 , tt) → F.reads x (4 , tt) ∙ cup-loop-zero 54 ∙ D.quiet x (4 , tt) tt
            (5 , tt) → F.reads x (5 , tt) ∙ D.reads x (5 , tt)
            (6 , tt) → F.reads x (6 , tt) ∙ D.reads x (6 , tt)
            (7 , tt) → F.reads x (7 , tt) ∙ D.reads x (7 , tt)
            (8 , tt) → F.reads x (8 , tt) ∙ D.reads x (8 , tt)
            (9 , tt) → F.reads x (9 , tt) ∙ D.reads x (9 , tt)

open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import AdamsTerms using (H; module At)
open ST using (∣_∣₂; squash₂)
open IsGroupHom

open import StableProfiles using (P2; P3; R3)
open import AdamsStage using (Spots; module State)
import ProbeUpperRestriction as Restrict
import TwentyRelativeStage as Stage
import LoopTrackSum

import ProbeNinthAction

module Over (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : Stage.At.Realization false X o ready presented) where
  module A = Restrict.Over X o ready presented v
    using (module C; module V; module Full; a₀; a₁; a₂; a₃; a₄; a₅)
  module C = A.C

  Y = C.next
  module Over-map {U : Pointed₀} (cu : isConnected 42 (typ U)) (g g′ : U →∙ Y) where
    module M (n : ℕ) = AbGroupStr (snd (H U n))
    Low = (coHomFun∙ 46 g′ A.a₀ ≡ coHomFun∙ 46 g A.a₀) ×
      (coHomFun∙ 53 g′ A.a₁ ≡ coHomFun∙ 53 g A.a₁) ×
      (coHomFun∙ 55 g′ A.a₂ ≡ coHomFun∙ 55 g A.a₂) ×
      (coHomFun∙ 60 g′ A.a₃ ≡ coHomFun∙ 60 g A.a₃)
    Delta = Σ[ z ∈ fst (H U 62) ] M._+_ 63 (coHomFun∙ 63 g A.a₅) (coHomFun∙ 63 g′ A.a₅) ≡ SqRed⁺ 62 1 z

    module Along (p : (x : typ U) → ProbeNinthAction.On.Core C.F.q (fst g x) (fst g′ x)) where
      module N = ProbeFiveChanges.Compare.At-map C.F.q g g′ p using (Pick; exists; module Chosen)
      private
        module Chosen (a : N.Pick) where
          module D = N.Chosen a using (a; b; c; d₀; e; turns)
          module P = A.Full U D.a D.b D.c D.d₀ D.e using (j; module A; module J; fifth)
          module J = LoopTrackSum.Along C.F.q U 40 cu P.A.v g using (shift; formula)
          abstract
            rule : (r : ℕ) (bound : 2 + r ≤ 82) (w : fst (H Y r)) →
              coHomFun∙ r g′ w ≡ M._+_ r (coHomFun∙ r g w) (coHomFun∙ r P.j w)
            rule r bound w = sym (Functor.homotopy ℤ/2 r J.shift g′ D.turns w)
              ∙ J.formula r bound w

            low₀ : coHomFun∙ 46 g′ A.a₀ ≡ coHomFun∙ 46 g A.a₀
            low₀ = rule 46 (34 , refl) A.a₀
              ∙ cong (M._+_ 46 (coHomFun∙ 46 g A.a₀)) (P.J.read₀ A.a₀
                (cong (A.V.R.High.pull 46 (37 , refl)) (sym (snd (v (0 , tt))))
                  ∙ A.V.R.boundary 46 (37 , refl) A.a₀)) ∙ M.+IdR 46 _
            low₁ : coHomFun∙ 53 g′ A.a₁ ≡ coHomFun∙ 53 g A.a₁
            low₁ = rule 53 (27 , refl) A.a₁
              ∙ cong (M._+_ 53 (coHomFun∙ 53 g A.a₁)) (P.J.read₁ A.a₁
                (cong (A.V.R.High.pull 53 (30 , refl)) (sym (snd (v (1 , tt))))
                  ∙ A.V.R.boundary 53 (30 , refl) A.a₁)) ∙ M.+IdR 53 _
            low₂ : coHomFun∙ 55 g′ A.a₂ ≡ coHomFun∙ 55 g A.a₂
            low₂ = rule 55 (25 , refl) A.a₂
              ∙ cong (M._+_ 55 (coHomFun∙ 55 g A.a₂)) (P.J.read₂ A.a₂
                (cong (A.V.R.High.pull 55 (28 , refl)) (sym (snd (v (2 , tt))))
                  ∙ A.V.R.boundary 55 (28 , refl) A.a₂)) ∙ M.+IdR 55 _
            low₃ : coHomFun∙ 60 g′ A.a₃ ≡ coHomFun∙ 60 g A.a₃
            low₃ = rule 60 (20 , refl) A.a₃
              ∙ cong (M._+_ 60 (coHomFun∙ 60 g A.a₃)) (P.J.read₃ A.a₃
                (cong (A.V.R.High.pull 60 (23 , refl)) (sym (snd (v (3 , tt))))
                  ∙ A.V.R.boundary 60 (23 , refl) A.a₃)) ∙ M.+IdR 60 _
            last : Delta
            last = ∣ D.a ∣₂ , cong (M._+_ 63 x) (rule 63 (17 , refl) A.a₅)
              ∙ M.+Assoc 63 x x (coHomFun∙ 63 P.j A.a₅)
              ∙ cong₂ (M._+_ 63) (At.red-two U 63 x) P.fifth ∙ M.+IdL 63 _
              where
              x : fst (H U 63)
              x = coHomFun∙ 63 g A.a₅

      abstract
        same : Low
        same = T.rec (isProp× (squash₂ _ _) (isProp× (squash₂ _ _) (isProp× (squash₂ _ _) (squash₂ _ _))))
          (λ a → Chosen.low₀ a , Chosen.low₁ a , Chosen.low₂ a , Chosen.low₃ a) N.exists
        difference : T.∥ Delta ∥₁
        difference = T.map Chosen.last N.exists
