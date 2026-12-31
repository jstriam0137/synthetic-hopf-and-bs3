{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeThirdTracks where

-- Pointwise preservation of every slot except the third one.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero; cup-loop∙; cup-suspend)
open import TwentyRelativeDomain using (K)

open import ProbeUpperAlignment using (L; d)
import ProbeUpperAlignment
open import MarkedAdjointBoundary using (adj; post; Σ₊)
import ProbeRotationRows

open import Cubical.Foundations.GroupoidLaws using (lCancel; rUnit)
open import Cubical.Homotopy.Connected using (isConnected)
import LoopTrackSum
Other : ℕ → Type
Other 3 = ⊥
Other _ = Unit

module From (X : Pointed₀) (h : X →∙ K 53) where
  open ProbeRotationRows.On X h using (entry)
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

  private
    off : (x : typ X) (i : Fin 10) → Other (fst i) → fst (entry (fst i)) x ≡ pt (K (d i))
    off x (0 , _) _ = refl
    off x (1 , _) _ = refl
    off x (2 , _) _ = refl
    off x (3 , _) ()
    off x (suc (suc (suc (suc i))) , _) _ = refl

    abstract
      shift : {Y : Type} {a b c : Y} (p : a ≡ c) (q : b ≡ c) (l : c ≡ c)
        → l ≡ refl → p ∙ (sym q ∙ sym (l ∙ sym q)) ≡ p
      shift p q l e = cong (p ∙_) (cong (sym q ∙_) (cong sym
        (cong (_∙ sym q) e ∙ sym (lUnit _))) ∙ lCancel q) ∙ sym (rUnit p)

  module For {B : Pointed₀} (q : B →∙ L) (c : isConnected 52 (typ X))
      (g : X →∙ ProbeUpperAlignment.On.Y q) where
    private module A = LoopTrackSum.Along q X 50 c v g using (shift)
    private module M = ProbeUpperAlignment.On q using (part)
    abstract
      keeps : (x : typ X) (i : Fin 10) → Other (fst i) →
        M.part (fst A.shift x) i ≡ M.part (fst g x) i
      keeps x i t = shift (M.part (fst g x) i) (λ k → snd q k i) (λ k → loop x k i)
        (reads x i ∙ cong (cup-loop (d i)) (off x i t) ∙ cup-loop-zero (d i))
