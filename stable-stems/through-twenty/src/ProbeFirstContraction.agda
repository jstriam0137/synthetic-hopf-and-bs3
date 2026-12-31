{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeFirstContraction where

-- A contraction of Sq¹ in the two required stable windows.
-- Decrease an odd outer index by one and send an even one to zero.
open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Admissible)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

private
  odd : ℕ → Bool
  odd zero = false
  odd (suc zero) = true
  odd (suc (suc n)) = odd n

  previous : Word → Word
  previous (suc i ∷ w) = i ∷ w
  previous _ = []

  active : Word → Bool
  active (i ∷ _) = odd i
  active _ = false

module WindowMap (n k : ℕ) (u : Window.Basis.Extend n (suc k)) where
  module A = Window n k
  module B = Window n (suc k)
  value : Word → fst (H A.X (suc (n + k)))
  value w with active w
  ... | true = A.point (previous w)
  ... | false = 0ₕ∙ _
  e = u (H A.X (suc (n + k))) (A.A.red-two (suc (n + k))) (λ t → value (fst t))
  m = fst e

  abstract
    reads : (w : Word) (p : Admissible w) (q : n + HopfInvariantOne.Algebra.AdmissibleWords.degree w ≡ n + suc k)
      → fst m (B.point w) ≡ value w
    reads w p q = snd e (w , p , q)

module On48 (g : Window.Basis.Generate 47 15)
    (lo : Window.Basis.Extend 47 15) (hi : Window.Basis.Extend 47 16) where
  X = K 48
  module F = WindowMap 47 14 lo
  module G = WindowMap 47 15 hi
  module L = F.A
  module M = F.B
  private module N = G.B
  module A = At X
  module V = AbGroupStr (snd (H X 63))
  module T′ = AbGroupStr (snd A.V)

  h = addGroupHom (H X 63) (H X 63) (compGroupHom F.m (SqRed⁺Hom 62 1))
    (compGroupHom (SqRed⁺Hom 63 1) G.m)

  private
    abstract
      same : (p q : Word) →
        Cancel.normal-parity 2 (p ∷ []) ≡ Cancel.normal-parity 2 (q ∷ []) →
        M.R.value p ≡ M.R.value q
      same p q e = sym (T′.+IdR _) ∙ sym (M.R.sound 2 (p ∷ []))
        ∙ cong M.R.read e ∙ M.R.sound 2 (q ∷ []) ∙ T′.+IdR _

      closed : (p : Word) → Cancel.normal-parity 2 (p ∷ []) ≡ [] → M.R.value p ≡ T′.0g
      closed p e = sym (T′.+IdR _) ∙ M.R.cancels 2 (p ∷ []) e

      even-step : (p q : Word) → output 48 p ≡ 63 → output 48 q ≡ 64 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 63 1 (M.point p) ≡ N.point q
      even-step p q a b e = A.R.faithful 64 _ _ (A.R.square 63 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 62 48 p M.u a) ∙ e ∙ sym (A.evaluate 63 48 q M.u b))

      odd-step : (p q : Word) → output 48 p ≡ 62 → output 48 q ≡ 63 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 62 1 (L.point p) ≡ M.point q
      odd-step p q a b e = A.R.faithful 63 _ _ (A.R.square 62 1 (L.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 48 p M.u a) ∙ e ∙ sym (A.evaluate 62 48 q M.u b))

      odd-zero : (p : Word) → output 48 p ≡ 63 → M.R.value (1 ∷ p) ≡ T′.0g → SqRed⁺ 63 1 (M.point p) ≡ 0ₕ∙ 64
      odd-zero p a e = A.R.faithful 64 _ _ (A.R.square 63 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 62 48 p M.u a) ∙ e ∙ sym (pres1 (snd (A.R.embed 64))))

      c8x4x2x1 : fst h (M.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])) ≡ M.point (8 ∷ 4 ∷ 2 ∷ 1 ∷ [])
      c8x4x2x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) refl refl (same (1 ∷ 8 ∷ 4 ∷ 2 ∷ 1 ∷ []) (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) refl))
         ∙ G.reads (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c9x4x2 : fst h (M.point (9 ∷ 4 ∷ 2 ∷ [])) ≡ M.point (9 ∷ 4 ∷ 2 ∷ [])
      c9x4x2 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
         ∙ odd-step (8 ∷ 4 ∷ 2 ∷ []) (9 ∷ 4 ∷ 2 ∷ []) refl refl (same (1 ∷ 8 ∷ 4 ∷ 2 ∷ []) (9 ∷ 4 ∷ 2 ∷ []) refl))
        (cong (fst G.m) (odd-zero (9 ∷ 4 ∷ 2 ∷ []) refl (closed (1 ∷ 9 ∷ 4 ∷ 2 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c10x4x1 : fst h (M.point (10 ∷ 4 ∷ 1 ∷ [])) ≡ M.point (10 ∷ 4 ∷ 1 ∷ [])
      c10x4x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (10 ∷ 4 ∷ 1 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (10 ∷ 4 ∷ 1 ∷ []) (11 ∷ 4 ∷ 1 ∷ []) refl refl (same (1 ∷ 10 ∷ 4 ∷ 1 ∷ []) (11 ∷ 4 ∷ 1 ∷ []) refl))
         ∙ G.reads (11 ∷ 4 ∷ 1 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c10x5 : fst h (M.point (10 ∷ 5 ∷ [])) ≡ M.point (10 ∷ 5 ∷ [])
      c10x5 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (10 ∷ 5 ∷ []) ((9 , refl) , (0 , refl) , (4 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (10 ∷ 5 ∷ []) (11 ∷ 5 ∷ []) refl refl (same (1 ∷ 10 ∷ 5 ∷ []) (11 ∷ 5 ∷ []) refl))
         ∙ G.reads (11 ∷ 5 ∷ []) ((10 , refl) , (1 , refl) , (4 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c11x3x1 : fst h (M.point (11 ∷ 3 ∷ 1 ∷ [])) ≡ M.point (11 ∷ 3 ∷ 1 ∷ [])
      c11x3x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (10 ∷ 3 ∷ 1 ∷ []) (11 ∷ 3 ∷ 1 ∷ []) refl refl (same (1 ∷ 10 ∷ 3 ∷ 1 ∷ []) (11 ∷ 3 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (11 ∷ 3 ∷ 1 ∷ []) refl (closed (1 ∷ 11 ∷ 3 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c11x4 : fst h (M.point (11 ∷ 4 ∷ [])) ≡ M.point (11 ∷ 4 ∷ [])
      c11x4 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
         ∙ odd-step (10 ∷ 4 ∷ []) (11 ∷ 4 ∷ []) refl refl (same (1 ∷ 10 ∷ 4 ∷ []) (11 ∷ 4 ∷ []) refl))
        (cong (fst G.m) (odd-zero (11 ∷ 4 ∷ []) refl (closed (1 ∷ 11 ∷ 4 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c12x2x1 : fst h (M.point (12 ∷ 2 ∷ 1 ∷ [])) ≡ M.point (12 ∷ 2 ∷ 1 ∷ [])
      c12x2x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (12 ∷ 2 ∷ 1 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (12 ∷ 2 ∷ 1 ∷ []) (13 ∷ 2 ∷ 1 ∷ []) refl refl (same (1 ∷ 12 ∷ 2 ∷ 1 ∷ []) (13 ∷ 2 ∷ 1 ∷ []) refl))
         ∙ G.reads (13 ∷ 2 ∷ 1 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c12x3 : fst h (M.point (12 ∷ 3 ∷ [])) ≡ M.point (12 ∷ 3 ∷ [])
      c12x3 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (12 ∷ 3 ∷ []) ((11 , refl) , (6 , refl) , (2 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (12 ∷ 3 ∷ []) (13 ∷ 3 ∷ []) refl refl (same (1 ∷ 12 ∷ 3 ∷ []) (13 ∷ 3 ∷ []) refl))
         ∙ G.reads (13 ∷ 3 ∷ []) ((12 , refl) , (7 , refl) , (2 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c13x2 : fst h (M.point (13 ∷ 2 ∷ [])) ≡ M.point (13 ∷ 2 ∷ [])
      c13x2 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
         ∙ odd-step (12 ∷ 2 ∷ []) (13 ∷ 2 ∷ []) refl refl (same (1 ∷ 12 ∷ 2 ∷ []) (13 ∷ 2 ∷ []) refl))
        (cong (fst G.m) (odd-zero (13 ∷ 2 ∷ []) refl (closed (1 ∷ 13 ∷ 2 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c14x1 : fst h (M.point (14 ∷ 1 ∷ [])) ≡ M.point (14 ∷ 1 ∷ [])
      c14x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (14 ∷ 1 ∷ []) ((13 , refl) , (12 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (14 ∷ 1 ∷ []) (15 ∷ 1 ∷ []) refl refl (same (1 ∷ 14 ∷ 1 ∷ []) (15 ∷ 1 ∷ []) refl))
         ∙ G.reads (15 ∷ 1 ∷ []) ((14 , refl) , (13 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c15 : fst h (M.point (15 ∷ [])) ≡ M.point (15 ∷ [])
      c15 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (15 ∷ []) ((14 , refl) , tt , tt) refl)
         ∙ odd-step (14 ∷ []) (15 ∷ []) refl refl (same (1 ∷ 14 ∷ []) (15 ∷ []) refl))
        (cong (fst G.m) (odd-zero (15 ∷ []) refl (closed (1 ∷ 15 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

  abstract
    identity : (x : fst (H X 63)) → fst h x ≡ x
    identity = M.all g (λ x → fst h x ≡ x) (λ _ → V.is-set _ _) (pres1 (snd h))
      (λ x y p q → pres· (snd h) x y ∙ cong₂ V._+_ p q)
      (c8x4x2x1 , c9x4x2 , c10x4x1 , c10x5 , c11x3x1 , c11x4 , c12x2x1 , c12x3 , c13x2 , c14x1 , c15 , tt)

    fill : (x : fst (H X 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 → SqRed⁺ 62 1 (fst F.m x) ≡ x
    fill x p = sym (V.+IdR _) ∙ cong (SqRed⁺ 62 1 (fst F.m x) V.+_)
      (sym (cong (fst G.m) p ∙ pres1 (snd G.m))) ∙ identity x

module On51 (g : Window.Basis.Generate 50 12)
    (lo : Window.Basis.Extend 50 12) (hi : Window.Basis.Extend 50 13) where
  X = K 51
  module F = WindowMap 50 11 lo
  module G = WindowMap 50 12 hi
  module L = F.A
  module M = F.B
  private module N = G.B
  module A = At X
  module V = AbGroupStr (snd (H X 63))
  module T′ = AbGroupStr (snd A.V)

  h = addGroupHom (H X 63) (H X 63) (compGroupHom F.m (SqRed⁺Hom 62 1))
    (compGroupHom (SqRed⁺Hom 63 1) G.m)

  private
    abstract
      same : (p q : Word) →
        Cancel.normal-parity 2 (p ∷ []) ≡ Cancel.normal-parity 2 (q ∷ []) →
        M.R.value p ≡ M.R.value q
      same p q e = sym (T′.+IdR _) ∙ sym (M.R.sound 2 (p ∷ []))
        ∙ cong M.R.read e ∙ M.R.sound 2 (q ∷ []) ∙ T′.+IdR _

      closed : (p : Word) → Cancel.normal-parity 2 (p ∷ []) ≡ [] → M.R.value p ≡ T′.0g
      closed p e = sym (T′.+IdR _) ∙ M.R.cancels 2 (p ∷ []) e

      even-step : (p q : Word) → output 51 p ≡ 63 → output 51 q ≡ 64 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 63 1 (M.point p) ≡ N.point q
      even-step p q a b e = A.R.faithful 64 _ _ (A.R.square 63 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 62 51 p M.u a) ∙ e ∙ sym (A.evaluate 63 51 q M.u b))

      odd-step : (p q : Word) → output 51 p ≡ 62 → output 51 q ≡ 63 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 62 1 (L.point p) ≡ M.point q
      odd-step p q a b e = A.R.faithful 63 _ _ (A.R.square 62 1 (L.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 51 p M.u a) ∙ e ∙ sym (A.evaluate 62 51 q M.u b))

      odd-zero : (p : Word) → output 51 p ≡ 63 → M.R.value (1 ∷ p) ≡ T′.0g → SqRed⁺ 63 1 (M.point p) ≡ 0ₕ∙ 64
      odd-zero p a e = A.R.faithful 64 _ _ (A.R.square 63 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 62 51 p M.u a) ∙ e ∙ sym (pres1 (snd (A.R.embed 64))))

      c8x3x1 : fst h (M.point (8 ∷ 3 ∷ 1 ∷ [])) ≡ M.point (8 ∷ 3 ∷ 1 ∷ [])
      c8x3x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (8 ∷ 3 ∷ 1 ∷ []) ((7 , refl) , (2 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (8 ∷ 3 ∷ 1 ∷ []) (9 ∷ 3 ∷ 1 ∷ []) refl refl (same (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) (9 ∷ 3 ∷ 1 ∷ []) refl))
         ∙ G.reads (9 ∷ 3 ∷ 1 ∷ []) ((8 , refl) , (3 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c8x4 : fst h (M.point (8 ∷ 4 ∷ [])) ≡ M.point (8 ∷ 4 ∷ [])
      c8x4 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (8 ∷ 4 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (8 ∷ 4 ∷ []) (9 ∷ 4 ∷ []) refl refl (same (1 ∷ 8 ∷ 4 ∷ []) (9 ∷ 4 ∷ []) refl))
         ∙ G.reads (9 ∷ 4 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c9x2x1 : fst h (M.point (9 ∷ 2 ∷ 1 ∷ [])) ≡ M.point (9 ∷ 2 ∷ 1 ∷ [])
      c9x2x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (9 ∷ 2 ∷ 1 ∷ []) ((8 , refl) , (5 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (8 ∷ 2 ∷ 1 ∷ []) (9 ∷ 2 ∷ 1 ∷ []) refl refl (same (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) (9 ∷ 2 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (9 ∷ 2 ∷ 1 ∷ []) refl (closed (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c9x3 : fst h (M.point (9 ∷ 3 ∷ [])) ≡ M.point (9 ∷ 3 ∷ [])
      c9x3 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (9 ∷ 3 ∷ []) ((8 , refl) , (3 , refl) , (2 , refl) , tt , tt) refl)
         ∙ odd-step (8 ∷ 3 ∷ []) (9 ∷ 3 ∷ []) refl refl (same (1 ∷ 8 ∷ 3 ∷ []) (9 ∷ 3 ∷ []) refl))
        (cong (fst G.m) (odd-zero (9 ∷ 3 ∷ []) refl (closed (1 ∷ 9 ∷ 3 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c10x2 : fst h (M.point (10 ∷ 2 ∷ [])) ≡ M.point (10 ∷ 2 ∷ [])
      c10x2 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (10 ∷ 2 ∷ []) ((9 , refl) , (6 , refl) , (1 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (10 ∷ 2 ∷ []) (11 ∷ 2 ∷ []) refl refl (same (1 ∷ 10 ∷ 2 ∷ []) (11 ∷ 2 ∷ []) refl))
         ∙ G.reads (11 ∷ 2 ∷ []) ((10 , refl) , (7 , refl) , (1 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c11x1 : fst h (M.point (11 ∷ 1 ∷ [])) ≡ M.point (11 ∷ 1 ∷ [])
      c11x1 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (11 ∷ 1 ∷ []) ((10 , refl) , (9 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (10 ∷ 1 ∷ []) (11 ∷ 1 ∷ []) refl refl (same (1 ∷ 10 ∷ 1 ∷ []) (11 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (11 ∷ 1 ∷ []) refl (closed (1 ∷ 11 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c12 : fst h (M.point (12 ∷ [])) ≡ M.point (12 ∷ [])
      c12 = cong₂ V._+_
        (cong (SqRed⁺ 62 1) (F.reads (12 ∷ []) ((11 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 62 1)))
        (cong (fst G.m) (even-step (12 ∷ []) (13 ∷ []) refl refl (same (1 ∷ 12 ∷ []) (13 ∷ []) refl))
         ∙ G.reads (13 ∷ []) ((12 , refl) , tt , tt) refl)
        ∙ V.+IdL _

  abstract
    identity : (x : fst (H X 63)) → fst h x ≡ x
    identity = M.all g (λ x → fst h x ≡ x) (λ _ → V.is-set _ _) (pres1 (snd h))
      (λ x y p q → pres· (snd h) x y ∙ cong₂ V._+_ p q)
      (c8x3x1 , c8x4 , c9x2x1 , c9x3 , c10x2 , c11x1 , c12 , tt)

    fill : (x : fst (H X 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 → SqRed⁺ 62 1 (fst F.m x) ≡ x
    fill x p = sym (V.+IdR _) ∙ cong (SqRed⁺ 62 1 (fst F.m x) V.+_)
      (sym (cong (fst G.m) p ∙ pres1 (snd G.m))) ∙ identity x
