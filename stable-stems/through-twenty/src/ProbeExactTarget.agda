{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeExactTarget where

-- Identify the part of H⁶⁴(target) that can pull back to a first
-- square. The three complementary coordinates have even leading indices.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeEvenCoordinates where
  -- Even leading exponents cannot occur in the image of Sq¹.
  -- We need this observation for four coefficients only.
  open IsGroupHom

  open import SteenrodCoefficient using (module Window; module B)
  open import ProbeEquationReadings using (module Selector)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  import ProbeMatrix as M

  mixed : Word → Bool
  mixed (10 ∷ 5 ∷ 1 ∷ []) = true
  mixed _ = false

  open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)

  module Test48At63 (ext : Window.Basis.Extend 47 16) (gen : Window.Basis.Generate 47 15) where
    module A = Window 47 15
    module X = At (K 48)
    module On (w : Word → Bool) where
      module W = Selector 47 16 ext w using (accepted; bit; reads; χ)
      b = compGroupHom (SqRed⁺Hom {A = K 48} 63 1) W.χ
      abstract
        read : (u : Word) (e : output 48 u ≡ 63) → W.accepted 3 (1 ∷ u) →
          A.read b u ≡ W.bit 3 (1 ∷ u)
        read u e z = cong (fst b) (sym (A.on-point u e))
          ∙ W.reads 3 (1 ∷ u) (SqRed⁺ 63 1 (subst (λ j → fst (H (K 48) j)) e (X.R.reduced-word 48 u A.u)))
            (X.R.square 63 1 (subst (λ j → fst (H (K 48) j)) e (X.R.reduced-word 48 u A.u)) ∙ cong (fst (X.T.Sq 1))
              (sym (λ i → fst (X.R.embed (e i))
                (subst-filler (λ j → fst (H (K 48) j)) e (X.R.reduced-word 48 u A.u) i))
                ∙ X.R.word-agrees 48 u A.u)) z
    module Lmixed = On mixed using (b; read)
    abstract
      cross : (x : fst (H (K 48) 63)) → fst Lmixed.b x ≡ false
      cross = A.zero-on gen Lmixed.b
        (Lmixed.read (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) refl tt
         , Lmixed.read (9 ∷ 4 ∷ 2 ∷ []) refl tt
         , Lmixed.read (10 ∷ 4 ∷ 1 ∷ []) refl tt
         , Lmixed.read (10 ∷ 5 ∷ []) refl tt
         , Lmixed.read (11 ∷ 3 ∷ 1 ∷ []) refl tt
         , Lmixed.read (11 ∷ 4 ∷ []) refl tt
         , Lmixed.read (12 ∷ 2 ∷ 1 ∷ []) refl tt
         , Lmixed.read (12 ∷ 3 ∷ []) refl tt
         , Lmixed.read (13 ∷ 2 ∷ []) refl tt
         , Lmixed.read (14 ∷ 1 ∷ []) refl tt
         , Lmixed.read (15 ∷ []) refl tt , tt)

  module Test51At63 (ext : Window.Basis.Extend 50 13) (gen : Window.Basis.Generate 50 12) where
    module A = Window 50 12
    module X = At (K 51)
    module On (w : Word → Bool) where
      module W = Selector 50 13 ext w using (accepted; bit; reads; χ)
      b = compGroupHom (SqRed⁺Hom {A = K 51} 63 1) W.χ
      abstract
        read : (u : Word) (e : output 51 u ≡ 63) → W.accepted 3 (1 ∷ u) →
          A.read b u ≡ W.bit 3 (1 ∷ u)
        read u e z = cong (fst b) (sym (A.on-point u e))
          ∙ W.reads 3 (1 ∷ u) (SqRed⁺ 63 1 (subst (λ j → fst (H (K 51) j)) e (X.R.reduced-word 51 u A.u)))
            (X.R.square 63 1 (subst (λ j → fst (H (K 51) j)) e (X.R.reduced-word 51 u A.u)) ∙ cong (fst (X.T.Sq 1))
              (sym (λ i → fst (X.R.embed (e i))
                (subst-filler (λ j → fst (H (K 51) j)) e (X.R.reduced-word 51 u A.u) i))
                ∙ X.R.word-agrees 51 u A.u)) z
    module Lhigh = On M.wg using (b; read)
    abstract
      high : (x : fst (H (K 51) 63)) → fst Lhigh.b x ≡ false
      high = A.zero-on gen Lhigh.b
        (Lhigh.read (8 ∷ 3 ∷ 1 ∷ []) refl tt
         , Lhigh.read (8 ∷ 4 ∷ []) refl tt
         , Lhigh.read (9 ∷ 2 ∷ 1 ∷ []) refl tt
         , Lhigh.read (9 ∷ 3 ∷ []) refl tt
         , Lhigh.read (10 ∷ 2 ∷ []) refl tt
         , Lhigh.read (11 ∷ 1 ∷ []) refl tt
         , Lhigh.read (12 ∷ []) refl tt , tt)
    module Ltop = On M.wt using (b; read)
    abstract
      top : (x : fst (H (K 51) 63)) → fst Ltop.b x ≡ false
      top = A.zero-on gen Ltop.b
        (Ltop.read (8 ∷ 3 ∷ 1 ∷ []) refl tt
         , Ltop.read (8 ∷ 4 ∷ []) refl tt
         , Ltop.read (9 ∷ 2 ∷ 1 ∷ []) refl tt
         , Ltop.read (9 ∷ 3 ∷ []) refl tt
         , Ltop.read (10 ∷ 2 ∷ []) refl tt
         , Ltop.read (11 ∷ 1 ∷ []) refl tt
         , Ltop.read (12 ∷ []) refl tt , tt)

open IsGroupHom

open import TowerProbeEquations using (target; module I; module C; module From)
open import ProbeTargetCover using (g; t)
open import ProbeTargetWords using (s₈; s₆₂; s₉; s₆₃; s₇₂)
open import TowerProbe using (G; ir; iv)
open import SteenrodCoefficient using (module Window; module B)
open import BinarySubspace using (Subspace; has)
import ProbeDecoder
import ProbeMatrix as M

private module Even = ProbeEvenCoordinates using (module Test48At63; module Test51At63; mixed)
open Even using (mixed)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

private
  module A = At target
  module H₀ = AbGroupStr (snd A.V)
  module Ops = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 55) ProbeTargetWords.hh)
    using (read; sound; value)
  abstract
    same : (p q : Word) →
      Cancel.normal-parity 2 (p ∷ []) ≡ Cancel.normal-parity 2 (q ∷ []) →
      Ops.value p ≡ Ops.value q
    same p q e = sym (H₀.+IdR _) ∙ sym (Ops.sound 2 (p ∷ []))
      ∙ cong Ops.read e ∙ Ops.sound 2 (q ∷ []) ∙ H₀.+IdR _

    sq₇₂ : SqRed⁺ 63 1 s₆₂ ≡ s₇₂
    sq₇₂ = A.R.faithful 64 _ _ (A.R.word-agrees 55 (1 ∷ 6 ∷ 2 ∷ []) ProbeTargetWords.hh
      ∙ same (1 ∷ 6 ∷ 2 ∷ []) (7 ∷ 2 ∷ []) refl
      ∙ sym (A.R.word-agrees 55 (7 ∷ 2 ∷ []) ProbeTargetWords.hh))

    sq₉ : SqRed⁺ 63 1 s₈ ≡ s₉
    sq₉ = A.R.faithful 64 _ _ (A.R.word-agrees 55 (1 ∷ 8 ∷ []) ProbeTargetWords.hh
      ∙ same (1 ∷ 8 ∷ []) (9 ∷ []) refl
      ∙ sym (A.R.word-agrees 55 (9 ∷ []) ProbeTargetWords.hh))

module Test64 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
    (r : Window.Basis.Extend 47 16) (v : Window.Basis.Extend 50 13)
    (cover : (P : Subspace (H target 64)) →
      has P s₆₃ → has P s₇₂ → has P s₉ → has P ∣ g ∣₂ → has P ∣ t ∣₂ →
      (x : fst (H target 64)) → has P x) where
  module D = ProbeDecoder.At (H target 64) (At.red-two target 64)
    using (Entry; correct; hit; scale; skip)
  private module J63 = M.R64 c e r mixed using (module X; on63; on72; on9; ong; ont; row)
  private module J72 = M.R64 c e r M.w72 using (on63; on72; on9; ong; ont; row)
  private module J9 = M.V64 c e v M.w9 using (on63; on72; on9; ong; ont; row)
  private module Jg = M.V64 c e v M.wg using (module X; on63; on72; on9; ong; ont; row)
  private module Jt = M.V64 c e v M.wt using (module X; on63; on72; on9; ong; ont; row)
  b4 : D.Entry
  b4 = ∣ t ∣₂ , Jt.row
  l4 = b4 ∷ []
  b3 : D.Entry
  b3 = ∣ g ∣₂ , Jg.row
  l3 = b3 ∷ l4
  b2 : D.Entry
  b2 = s₉ , addGroupHom (H target 64) Scalars J9.row J72.row
  l2 = b2 ∷ l3
  b1 : D.Entry
  b1 = s₇₂ , J72.row
  l1 = b1 ∷ l2
  b0 : D.Entry
  b0 = s₆₃ , addGroupHom (H target 64) Scalars J63.row (addGroupHom (H target 64) Scalars Jg.row Jt.row)
  l0 = b0 ∷ l1

  module L = ProbeDecoder.At (H target 63) (At.red-two target 63)
    using (Entry; correct; hit; scale; skip)
  module U = AbGroupStr (snd (H target 63))
  module V = AbGroupStr (snd (H target 64))

  down : fst (H target 64) → fst (H target 63)
  down x = L.scale s₆₂ (fst (snd b1) x) U.+ L.scale s₈ (fst (snd b2) x)

  private
    abstract
      scale : (u : fst (H target 63)) (v : fst (H target 64)) → SqRed⁺ 63 1 u ≡ v →
        (q : Bool) → SqRed⁺ 63 1 (L.scale u q) ≡ D.scale v q
      scale u v p false = pres1 (snd (SqRed⁺Hom {A = target} 63 1))
      scale u v p true = p

  abstract
    exact : Window.Basis.Generate 47 15 → Window.Basis.Generate 50 12 →
      (x : fst (H target 64)) (a : fst (H (K 48) 63)) (b : fst (H (K 51) 63)) →
      coHomFun∙ 64 (From.equations c ∘∙ ir) x ≡ SqRed⁺ 63 1 a →
      coHomFun∙ 64 (From.equations c ∘∙ iv) x ≡ SqRed⁺ 63 1 b →
      SqRed⁺ 63 1 (down x) ≡ x
    exact gr gv x a b p q = pres· (snd (SqRed⁺Hom {A = target} 63 1))
        (L.scale s₆₂ (fst (snd b1) x)) (L.scale s₈ (fst (snd b2) x))
      ∙ cong₂ V._+_ (scale _ _ sq₇₂ (fst (snd b1) x)) (scale _ _ sq₉ (fst (snd b2) x))
      ∙ sym (D.skip {s = l1} {x = x} {e = b0} (cong₂ B._+_ x63 (cong₂ B._+_ xg xt))
          (cong (D.scale s₇₂ (fst (snd b1) x) V.+_)
            (cong (D.scale s₉ (fst (snd b2) x) V.+_)
              (D.skip {s = l4} {x = x} {e = b3} xg (D.skip {s = []} {x = x} {e = b4} xt refl))
            ∙ V.+IdR _)))
      ∙ cover (D.correct l0) p63 p72 p9 pg ptop x
      where
      x63 : fst J63.row x ≡ false
      x63 = cong (fst J63.X.χ) p ∙ Even.Test48At63.cross r gr a
      xg : fst Jg.row x ≡ false
      xg = cong (fst Jg.X.χ) q ∙ Even.Test51At63.high v gv b
      xt : fst Jt.row x ≡ false
      xt = cong (fst Jt.X.χ) q ∙ Even.Test51At63.top v gv b
      p63 : has (D.correct l0) s₆₃
      p63 = D.hit {s = l1} {x = s₆₃} {c = snd b0} (cong₂ B._+_ J63.on63 (cong₂ B._+_ Jg.on63 Jt.on63)) (
          D.skip {s = l2} {x = s₆₃} {e = b1} J72.on63 (
          D.skip {s = l3} {x = s₆₃} {e = b2} (cong₂ B._+_ J9.on63 J72.on63) (
          D.skip {s = l4} {x = s₆₃} {e = b3} Jg.on63 (
          D.skip {s = []} {x = s₆₃} {e = b4} Jt.on63 (
          refl)))))
      p72 : has (D.correct l0) s₇₂
      p72 = D.skip {s = l1} {x = s₇₂} {e = b0} (cong₂ B._+_ J63.on72 (cong₂ B._+_ Jg.on72 Jt.on72)) (
          D.hit {s = l2} {x = s₇₂} {c = snd b1} J72.on72 (
          D.skip {s = l3} {x = s₇₂} {e = b2} (cong₂ B._+_ J9.on72 J72.on72) (
          D.skip {s = l4} {x = s₇₂} {e = b3} Jg.on72 (
          D.skip {s = []} {x = s₇₂} {e = b4} Jt.on72 (
          refl)))))
      p9 : has (D.correct l0) s₉
      p9 = D.skip {s = l1} {x = s₉} {e = b0} (cong₂ B._+_ J63.on9 (cong₂ B._+_ Jg.on9 Jt.on9)) (
          D.skip {s = l2} {x = s₉} {e = b1} J72.on9 (
          D.hit {s = l3} {x = s₉} {c = snd b2} (cong₂ B._+_ J9.on9 J72.on9) (
          D.skip {s = l4} {x = s₉} {e = b3} Jg.on9 (
          D.skip {s = []} {x = s₉} {e = b4} Jt.on9 (
          refl)))))
      pg : has (D.correct l0) ∣ g ∣₂
      pg = D.skip {s = l1} {x = ∣ g ∣₂} {e = b0} (cong₂ B._+_ J63.ong (cong₂ B._+_ Jg.ong Jt.ong)) (
          D.skip {s = l2} {x = ∣ g ∣₂} {e = b1} J72.ong (
          D.skip {s = l3} {x = ∣ g ∣₂} {e = b2} (cong₂ B._+_ J9.ong J72.ong) (
          D.hit {s = l4} {x = ∣ g ∣₂} {c = snd b3} Jg.ong (
          D.skip {s = []} {x = ∣ g ∣₂} {e = b4} Jt.ong (
          refl)))))
      ptop : has (D.correct l0) ∣ t ∣₂
      ptop = D.skip {s = l1} {x = ∣ t ∣₂} {e = b0} (cong₂ B._+_ J63.ont (cong₂ B._+_ Jg.ont Jt.ont)) (
          D.skip {s = l2} {x = ∣ t ∣₂} {e = b1} J72.ont (
          D.skip {s = l3} {x = ∣ t ∣₂} {e = b2} (cong₂ B._+_ J9.ont J72.ont) (
          D.skip {s = l4} {x = ∣ t ∣₂} {e = b3} Jg.ont (
          D.hit {s = []} {x = ∣ t ∣₂} {c = snd b4} Jt.ont (
          refl)))))

  private
    d1 d2 : L.Entry
    d1 = s₆₂ , compGroupHom (SqRed⁺Hom 63 1) (snd b1)
    d2 = s₈ , compGroupHom (SqRed⁺Hom 63 1) (snd b2)
    ds = d1 ∷ d2 ∷ []

  abstract
    injective : ((P : Subspace (H target 63)) → has P s₆₂ → has P s₈ →
       (x : fst (H target 63)) → has P x) →
       (x : fst (H target 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 → x ≡ 0ₕ∙ 63
    injective span x t = sym (span (L.correct ds) p₆₂ p₈ x)
      ∙ L.skip {s = d2 ∷ []} {x = x} {e = d1} (cong (fst (snd b1)) t ∙ pres1 (snd (snd b1)))
        (L.skip {s = []} {x = x} {e = d2} (cong (fst (snd b2)) t ∙ pres1 (snd (snd b2))) refl)
      where
      p₆₂ : has (L.correct ds) s₆₂
      p₆₂ = L.hit {s = d2 ∷ []} {x = s₆₂} {c = snd d1} (cong (fst (snd b1)) sq₇₂ ∙ J72.on72)
        (L.skip {s = []} {x = s₆₂} {e = d2}
          (cong (fst (snd b2)) sq₇₂ ∙ cong₂ B._+_ J9.on72 J72.on72) refl)
      p₈ : has (L.correct ds) s₈
      p₈ = L.skip {s = d2 ∷ []} {x = s₈} {e = d1} (cong (fst (snd b1)) sq₉ ∙ J72.on9)
        (L.hit {s = []} {x = s₈} {c = snd d2}
          (cong (fst (snd b2)) sq₉ ∙ cong₂ B._+_ J9.on9 J72.on9) refl)
