{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeUpperTurns where

-- The adjoint of the suspended tuple realizes the four changes of
-- nullhomotopy at once. The result is a homotopy over the prescribed
-- base path and carries all lower coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero; cup-loop∙; cup-suspend)
open import TwentyRelativeDomain using (K)
open import ProbeUpperAlignment using (L; d)
import ProbeUpperAlignment
open import MarkedAdjointBoundary using (adj; post; Σ₊)
import ProbeUpperRows
import ProbeUpperAxis as J

module Full (X : Pointed₀) (a : X →∙ K 62) (b : X →∙ K 60)
    (c : X →∙ K 62) (d₀ : X →∙ K 63) (a₉ : X →∙ K 63) where
  open ProbeUpperRows.Full X a b c d₀ a₉ using (entry)
  v : Σ₊ X →∙ L
  fst v x i = fst (cup-suspend (d i) (entry (fst i))) x
  snd v = funExt (λ i → snd (cup-suspend (d i) (entry (fst i))))
  loop : typ X → pt L ≡ pt L
  loop = fst (adj {A = X} v)

  private
    at : (i : Fin 10) → L →∙ K (suc (d i))
    at i = (λ x → x i) , refl
  abstract
    reads : (x : typ X) (i : Fin 10)
      → _≡_ {A = pt L i ≡ pt L i} (λ k → loop x k i) (cup-loop (d i) (fst (entry (fst i)) x))
    reads x i = doubleCompPath-filler refl (λ k → loop x k i) refl
      ∙ funExt⁻ (cong fst (sym (post {A = X} v (at i))
        ∙ cong (adj {A = X}) (→∙Homogeneous≡ (isHomogeneousEM (suc (d i))) refl)
        ∙ Iso.ret ΩSuspAdjointIso (cup-loop∙ (d i) ∘∙ entry (fst i)))) x

module From (X : Pointed₀) (a : X →∙ K 62) (b : X →∙ K 60)
    (c : X →∙ K 62) (d₀ : X →∙ K 63) =
  Full X a b c d₀ (const∙ _ _)

module Compare {B : Pointed₀} (q : B →∙ L) where
  module A = ProbeUpperAlignment.On q
  open A using (Y; Aligned)
  rotate : typ Y → pt L ≡ pt L → typ Y
  rotate y l = fst y , snd y ∙ (sym (snd q) ∙ sym (l ∙ sym (snd q)))

  module At-map {X : Pointed₀} (g g′ : X →∙ Y) (p : (x : typ X) → Aligned (fst g x) (fst g′ x)) where
    module R = A.For g g′ p
    module D = R.A
    module Chosen (pick : R.Pick) where
      a : X →∙ K 62
      a = (λ x → D.turn x (5 , tt)) , fst pick
      b : X →∙ K 60
      b = (λ x → D.turn x (6 , tt)) , fst (snd pick)
      c : X →∙ K 62
      c = (λ x → D.turn x (7 , tt)) , fst (snd (snd pick))
      d₀ : X →∙ K 63
      d₀ = (λ x → D.turn x (8 , tt)) , snd (snd (snd pick))
      module F = From X a b c d₀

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
          (9 , tt) → F.reads x (9 , tt) ∙ cup-loop-zero 63 ∙ D.quiet x (9 , tt) tt

      module Match (u : X →∙ J.I.Z) (eq : J.I.s ∘∙ u ≡ a) where
        module W = From J.Z (J.I.s ∘∙ J.p₅) J.p₆ J.p₇ J.p₈
        z : X →∙ J.Z
        z = (λ x → fst u x , fst b x , fst c x , fst d₀ x) ,
          (λ i → snd u i , snd b i , snd c i , snd d₀ i)
        abstract
          same : (x : typ X) → rotate (fst g x) (W.loop (fst z x)) ≡ fst g′ x
          same x = cong (rotate (fst g x)) (λ k j i → each i k j) ∙ turns x
            where
            each : (i : Fin 10) → _≡_ {A = pt L i ≡ pt L i}
              (λ k → W.loop (fst z x) k i) (λ k → F.loop x k i)
            each (0 , tt) = W.reads (fst z x) (0 , tt) ∙ sym (F.reads x (0 , tt))
            each (1 , tt) = W.reads (fst z x) (1 , tt) ∙ sym (F.reads x (1 , tt))
            each (2 , tt) = W.reads (fst z x) (2 , tt) ∙ sym (F.reads x (2 , tt))
            each (3 , tt) = W.reads (fst z x) (3 , tt) ∙ sym (F.reads x (3 , tt))
            each (4 , tt) = W.reads (fst z x) (4 , tt) ∙ sym (F.reads x (4 , tt))
            each (5 , tt) = W.reads (fst z x) (5 , tt) ∙ cong (cup-loop 62) (funExt⁻ (cong fst eq) x) ∙ sym (F.reads x (5 , tt))
            each (6 , tt) = W.reads (fst z x) (6 , tt) ∙ sym (F.reads x (6 , tt))
            each (7 , tt) = W.reads (fst z x) (7 , tt) ∙ sym (F.reads x (7 , tt))
            each (8 , tt) = W.reads (fst z x) (8 , tt) ∙ sym (F.reads x (8 , tt))
            each (9 , tt) = W.reads (fst z x) (9 , tt) ∙ sym (F.reads x (9 , tt))
