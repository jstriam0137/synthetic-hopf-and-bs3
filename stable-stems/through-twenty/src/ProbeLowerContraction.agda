{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeLowerContraction where

-- The Sq¹ contraction one degree below the fifth observation.
open import Cubical.Foundations.Prelude hiding (fill)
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
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

open import ProbeFirstContraction using (module WindowMap)

module On48 (g : Window.Basis.Generate 47 14)
    (lo : Window.Basis.Extend 47 14) (hi : Window.Basis.Extend 47 15) where
  X = K 48
  module F = WindowMap 47 13 lo
  private module G = WindowMap 47 14 hi using (module B; m; reads)
  private module L = F.A
  module M = F.B

  module A = At X
  module V = AbGroupStr (snd (H X 62))
  module T′ = AbGroupStr (snd A.V)

  h = addGroupHom (H X 62) (H X 62) (compGroupHom F.m (SqRed⁺Hom 61 1))
    (compGroupHom (SqRed⁺Hom 62 1) G.m)

  private
    abstract
      same : (p q : Word) →
        Cancel.normal-parity 2 (p ∷ []) ≡ Cancel.normal-parity 2 (q ∷ []) →
        M.R.value p ≡ M.R.value q
      same p q e = sym (T′.+IdR _) ∙ sym (M.R.sound 2 (p ∷ []))
        ∙ cong M.R.read e ∙ M.R.sound 2 (q ∷ []) ∙ T′.+IdR _

      closed : (p : Word) → Cancel.normal-parity 2 (p ∷ []) ≡ [] → M.R.value p ≡ T′.0g
      closed p e = sym (T′.+IdR _) ∙ M.R.cancels 2 (p ∷ []) e

      even-step : (p q : Word) → output 48 p ≡ 62 → output 48 q ≡ 63 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 62 1 (M.point p) ≡ G.B.point q
      even-step p q a b e = A.R.faithful 63 _ _ (A.R.square 62 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 48 p M.u a) ∙ e ∙ sym (A.evaluate 62 48 q M.u b))

      odd-step : (p q : Word) → output 48 p ≡ 61 → output 48 q ≡ 62 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 61 1 (L.point p) ≡ M.point q
      odd-step p q a b e = A.R.faithful 62 _ _ (A.R.square 61 1 (L.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 60 48 p M.u a) ∙ e ∙ sym (A.evaluate 61 48 q M.u b))

      odd-zero : (p : Word) → output 48 p ≡ 62 → M.R.value (1 ∷ p) ≡ T′.0g → SqRed⁺ 62 1 (M.point p) ≡ 0ₕ∙ 63
      odd-zero p a e = A.R.faithful 63 _ _ (A.R.square 62 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 48 p M.u a) ∙ e ∙ sym (pres1 (snd (A.R.embed 63))))

      c8x4x2 : fst h (M.point (8 ∷ 4 ∷ 2 ∷ [])) ≡ M.point (8 ∷ 4 ∷ 2 ∷ [])
      c8x4x2 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (8 ∷ 4 ∷ 2 ∷ []) ((7 , refl) , (0 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (8 ∷ 4 ∷ 2 ∷ []) (9 ∷ 4 ∷ 2 ∷ []) refl refl (same (1 ∷ 8 ∷ 4 ∷ 2 ∷ []) (9 ∷ 4 ∷ 2 ∷ []) refl))
         ∙ G.reads (9 ∷ 4 ∷ 2 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (0 , refl) , (1 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c9x4x1 : fst h (M.point (9 ∷ 4 ∷ 1 ∷ [])) ≡ M.point (9 ∷ 4 ∷ 1 ∷ [])
      c9x4x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (9 ∷ 4 ∷ 1 ∷ []) ((8 , refl) , (1 , refl) , (3 , refl) , (2 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (8 ∷ 4 ∷ 1 ∷ []) (9 ∷ 4 ∷ 1 ∷ []) refl refl (same (1 ∷ 8 ∷ 4 ∷ 1 ∷ []) (9 ∷ 4 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (9 ∷ 4 ∷ 1 ∷ []) refl (closed (1 ∷ 9 ∷ 4 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c10x3x1 : fst h (M.point (10 ∷ 3 ∷ 1 ∷ [])) ≡ M.point (10 ∷ 3 ∷ 1 ∷ [])
      c10x3x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (10 ∷ 3 ∷ 1 ∷ []) ((9 , refl) , (4 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (10 ∷ 3 ∷ 1 ∷ []) (11 ∷ 3 ∷ 1 ∷ []) refl refl (same (1 ∷ 10 ∷ 3 ∷ 1 ∷ []) (11 ∷ 3 ∷ 1 ∷ []) refl))
         ∙ G.reads (11 ∷ 3 ∷ 1 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c10x4 : fst h (M.point (10 ∷ 4 ∷ [])) ≡ M.point (10 ∷ 4 ∷ [])
      c10x4 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (10 ∷ 4 ∷ []) ((9 , refl) , (2 , refl) , (3 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (10 ∷ 4 ∷ []) (11 ∷ 4 ∷ []) refl refl (same (1 ∷ 10 ∷ 4 ∷ []) (11 ∷ 4 ∷ []) refl))
         ∙ G.reads (11 ∷ 4 ∷ []) ((10 , refl) , (3 , refl) , (3 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c11x2x1 : fst h (M.point (11 ∷ 2 ∷ 1 ∷ [])) ≡ M.point (11 ∷ 2 ∷ 1 ∷ [])
      c11x2x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (11 ∷ 2 ∷ 1 ∷ []) ((10 , refl) , (7 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (10 ∷ 2 ∷ 1 ∷ []) (11 ∷ 2 ∷ 1 ∷ []) refl refl (same (1 ∷ 10 ∷ 2 ∷ 1 ∷ []) (11 ∷ 2 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (11 ∷ 2 ∷ 1 ∷ []) refl (closed (1 ∷ 11 ∷ 2 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c11x3 : fst h (M.point (11 ∷ 3 ∷ [])) ≡ M.point (11 ∷ 3 ∷ [])
      c11x3 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (11 ∷ 3 ∷ []) ((10 , refl) , (5 , refl) , (2 , refl) , tt , tt) refl)
         ∙ odd-step (10 ∷ 3 ∷ []) (11 ∷ 3 ∷ []) refl refl (same (1 ∷ 10 ∷ 3 ∷ []) (11 ∷ 3 ∷ []) refl))
        (cong (fst G.m) (odd-zero (11 ∷ 3 ∷ []) refl (closed (1 ∷ 11 ∷ 3 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c12x2 : fst h (M.point (12 ∷ 2 ∷ [])) ≡ M.point (12 ∷ 2 ∷ [])
      c12x2 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (12 ∷ 2 ∷ []) ((11 , refl) , (8 , refl) , (1 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (12 ∷ 2 ∷ []) (13 ∷ 2 ∷ []) refl refl (same (1 ∷ 12 ∷ 2 ∷ []) (13 ∷ 2 ∷ []) refl))
         ∙ G.reads (13 ∷ 2 ∷ []) ((12 , refl) , (9 , refl) , (1 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c13x1 : fst h (M.point (13 ∷ 1 ∷ [])) ≡ M.point (13 ∷ 1 ∷ [])
      c13x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (13 ∷ 1 ∷ []) ((12 , refl) , (11 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (12 ∷ 1 ∷ []) (13 ∷ 1 ∷ []) refl refl (same (1 ∷ 12 ∷ 1 ∷ []) (13 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (13 ∷ 1 ∷ []) refl (closed (1 ∷ 13 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c14 : fst h (M.point (14 ∷ [])) ≡ M.point (14 ∷ [])
      c14 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (14 ∷ []) ((13 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (14 ∷ []) (15 ∷ []) refl refl (same (1 ∷ 14 ∷ []) (15 ∷ []) refl))
         ∙ G.reads (15 ∷ []) ((14 , refl) , tt , tt) refl)
        ∙ V.+IdL _

  abstract
    identity : (x : fst (H X 62)) → fst h x ≡ x
    identity = M.all g (λ x → fst h x ≡ x) (λ _ → V.is-set _ _) (pres1 (snd h))
      (λ x y p q → pres· (snd h) x y ∙ cong₂ V._+_ p q)
      (c8x4x2 , c9x4x1 , c10x3x1 , c10x4 , c11x2x1 , c11x3 , c12x2 , c13x1 , c14 , tt)

    fill : (x : fst (H X 62)) → SqRed⁺ 62 1 x ≡ 0ₕ∙ 63 → SqRed⁺ 61 1 (fst F.m x) ≡ x
    fill x p = sym (V.+IdR _) ∙ cong (SqRed⁺ 61 1 (fst F.m x) V.+_)
      (sym (cong (fst G.m) p ∙ pres1 (snd G.m))) ∙ identity x

module On51 (g : Window.Basis.Generate 50 11)
    (lo : Window.Basis.Extend 50 11) (hi : Window.Basis.Extend 50 12) where
  X = K 51
  module F = WindowMap 50 10 lo
  private module G = WindowMap 50 11 hi using (module B; m; reads)
  private module L = F.A
  module M = F.B

  module A = At X
  module V = AbGroupStr (snd (H X 62))
  module T′ = AbGroupStr (snd A.V)

  h = addGroupHom (H X 62) (H X 62) (compGroupHom F.m (SqRed⁺Hom 61 1))
    (compGroupHom (SqRed⁺Hom 62 1) G.m)

  private
    abstract
      same : (p q : Word) →
        Cancel.normal-parity 2 (p ∷ []) ≡ Cancel.normal-parity 2 (q ∷ []) →
        M.R.value p ≡ M.R.value q
      same p q e = sym (T′.+IdR _) ∙ sym (M.R.sound 2 (p ∷ []))
        ∙ cong M.R.read e ∙ M.R.sound 2 (q ∷ []) ∙ T′.+IdR _

      closed : (p : Word) → Cancel.normal-parity 2 (p ∷ []) ≡ [] → M.R.value p ≡ T′.0g
      closed p e = sym (T′.+IdR _) ∙ M.R.cancels 2 (p ∷ []) e

      even-step : (p q : Word) → output 51 p ≡ 62 → output 51 q ≡ 63 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 62 1 (M.point p) ≡ G.B.point q
      even-step p q a b e = A.R.faithful 63 _ _ (A.R.square 62 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 51 p M.u a) ∙ e ∙ sym (A.evaluate 62 51 q M.u b))

      odd-step : (p q : Word) → output 51 p ≡ 61 → output 51 q ≡ 62 →
        M.R.value (1 ∷ p) ≡ M.R.value q → SqRed⁺ 61 1 (L.point p) ≡ M.point q
      odd-step p q a b e = A.R.faithful 62 _ _ (A.R.square 61 1 (L.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 60 51 p M.u a) ∙ e ∙ sym (A.evaluate 61 51 q M.u b))

      odd-zero : (p : Word) → output 51 p ≡ 62 → M.R.value (1 ∷ p) ≡ T′.0g → SqRed⁺ 62 1 (M.point p) ≡ 0ₕ∙ 63
      odd-zero p a e = A.R.faithful 63 _ _ (A.R.square 62 1 (M.point p)
        ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 51 p M.u a) ∙ e ∙ sym (pres1 (snd (A.R.embed 63))))

      c7x3x1 : fst h (M.point (7 ∷ 3 ∷ 1 ∷ [])) ≡ M.point (7 ∷ 3 ∷ 1 ∷ [])
      c7x3x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (7 ∷ 3 ∷ 1 ∷ []) ((6 , refl) , (1 , refl) , (2 , refl) , (1 , refl) , (0 , refl) , tt , tt) refl)
         ∙ odd-step (6 ∷ 3 ∷ 1 ∷ []) (7 ∷ 3 ∷ 1 ∷ []) refl refl (same (1 ∷ 6 ∷ 3 ∷ 1 ∷ []) (7 ∷ 3 ∷ 1 ∷ []) refl))
        (cong (fst G.m) (odd-zero (7 ∷ 3 ∷ 1 ∷ []) refl (closed (1 ∷ 7 ∷ 3 ∷ 1 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c8x2x1 : fst h (M.point (8 ∷ 2 ∷ 1 ∷ [])) ≡ M.point (8 ∷ 2 ∷ 1 ∷ [])
      c8x2x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (8 ∷ 2 ∷ 1 ∷ []) ((7 , refl) , (4 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (8 ∷ 2 ∷ 1 ∷ []) (9 ∷ 2 ∷ 1 ∷ []) refl refl (same (1 ∷ 8 ∷ 2 ∷ 1 ∷ []) (9 ∷ 2 ∷ 1 ∷ []) refl))
         ∙ G.reads (9 ∷ 2 ∷ 1 ∷ []) ((8 , refl) , (5 , refl) , (1 , refl) , (0 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c8x3 : fst h (M.point (8 ∷ 3 ∷ [])) ≡ M.point (8 ∷ 3 ∷ [])
      c8x3 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (8 ∷ 3 ∷ []) ((7 , refl) , (2 , refl) , (2 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (8 ∷ 3 ∷ []) (9 ∷ 3 ∷ []) refl refl (same (1 ∷ 8 ∷ 3 ∷ []) (9 ∷ 3 ∷ []) refl))
         ∙ G.reads (9 ∷ 3 ∷ []) ((8 , refl) , (3 , refl) , (2 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c9x2 : fst h (M.point (9 ∷ 2 ∷ [])) ≡ M.point (9 ∷ 2 ∷ [])
      c9x2 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (9 ∷ 2 ∷ []) ((8 , refl) , (5 , refl) , (1 , refl) , tt , tt) refl)
         ∙ odd-step (8 ∷ 2 ∷ []) (9 ∷ 2 ∷ []) refl refl (same (1 ∷ 8 ∷ 2 ∷ []) (9 ∷ 2 ∷ []) refl))
        (cong (fst G.m) (odd-zero (9 ∷ 2 ∷ []) refl (closed (1 ∷ 9 ∷ 2 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

      c10x1 : fst h (M.point (10 ∷ 1 ∷ [])) ≡ M.point (10 ∷ 1 ∷ [])
      c10x1 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (10 ∷ 1 ∷ []) ((9 , refl) , (8 , refl) , (0 , refl) , tt , tt) refl)
         ∙ pres1 (snd (SqRed⁺Hom {A = X} 61 1)))
        (cong (fst G.m) (even-step (10 ∷ 1 ∷ []) (11 ∷ 1 ∷ []) refl refl (same (1 ∷ 10 ∷ 1 ∷ []) (11 ∷ 1 ∷ []) refl))
         ∙ G.reads (11 ∷ 1 ∷ []) ((10 , refl) , (9 , refl) , (0 , refl) , tt , tt) refl)
        ∙ V.+IdL _

      c11 : fst h (M.point (11 ∷ [])) ≡ M.point (11 ∷ [])
      c11 = cong₂ V._+_
        (cong (SqRed⁺ 61 1) (F.reads (11 ∷ []) ((10 , refl) , tt , tt) refl)
         ∙ odd-step (10 ∷ []) (11 ∷ []) refl refl (same (1 ∷ 10 ∷ []) (11 ∷ []) refl))
        (cong (fst G.m) (odd-zero (11 ∷ []) refl (closed (1 ∷ 11 ∷ []) refl))
         ∙ pres1 (snd G.m))
        ∙ V.+IdR _

  abstract
    identity : (x : fst (H X 62)) → fst h x ≡ x
    identity = M.all g (λ x → fst h x ≡ x) (λ _ → V.is-set _ _) (pres1 (snd h))
      (λ x y p q → pres· (snd h) x y ∙ cong₂ V._+_ p q)
      (c7x3x1 , c8x2x1 , c8x3 , c9x2 , c10x1 , c11 , tt)

    fill : (x : fst (H X 62)) → SqRed⁺ 62 1 x ≡ 0ₕ∙ 63 → SqRed⁺ 61 1 (fst F.m x) ≡ x
    fill x p = sym (V.+IdR _) ∙ cong (SqRed⁺ 61 1 (fst F.m x) V.+_)
      (sym (cong (fst G.m) p ∙ pres1 (snd G.m))) ∙ identity x
