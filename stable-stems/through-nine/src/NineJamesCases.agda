{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesCases where

-- The marked element b is E of the nonzero class of π₁₁(S²).
-- Given the power-of-two bound, the remaining question is whether
-- a James lift of 15 times the generator of π₁₂(S⁵) doubles to b or zero.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π'; π'-comm; π'Gr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
import NextTargets as Next
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import LowClassification using (eleven-two)
open import NineGeometric using (A; target; nonzero)
open import NineGeometricKernel using (b; E; twice; survives)
open import NineJamesBound using (pow2)
import NineJamesBound as Bound
import NineGeometric as Geo
import NineGeometricKernel as Kernel
import NineJamesFour as Four
import JamesTest
import StemSeven.RimRunJames as Pairs

module M = Four.Mark A b
open M public using (Cases; Split; Cyclic)
open IsGroupHom

Double : fst A → Type₀
Double x = (pos 2 ℤ[ A ]· x ≡ 1π' 12) ⊎ (pos 2 ℤ[ A ]· x ≡ b)

module On (h : JamesTest.James) (p : JamesTest.Agreement h)
  (n : ℕ) (kill : Exponent (pow2 n) A) where
  open Geo.On h p using (H; realizes; detects)
  private module B = Bound.On h p n kill

  abstract
    double : (x : fst A) → Double x
    double x = T.rec (isProp⊎ (S.squash₂ _ _) (S.squash₂ _ _)
      (λ a c → survives (sym c ∙ a)))
      (λ { (v , e) → cases (invEq (fst eleven-two) v)
        (cong (fst E) (secEq (fst eleven-two) v) ∙ e) })
      (B.exact _ (homPresℤ· H x (pos 2) ∙ B.image-two x))
      where
      y : fst A
      y = pos 2 ℤ[ A ]· x
      P : fst Four.C₂ → Type₀
      P i = fst E (fst (fst eleven-two) i) ≡ y → Double x
      cases : (i : fst Four.C₂) → P i
      cases = ℤ/2-elim {A = P} (λ e → inl (sym e
        ∙ cong (fst E) (pres1 (snd eleven-two)) ∙ pres1 (snd E))) (λ e → inr (sym e))

  module Lift (x : fst A) (hx : fst H x ≡ target) where
    private
      different : ¬ (x ≡ b)
      different r = nonzero (sym hx ∙ cong (fst H) r
        ∙ Kernel.On.killed h p (fst (fst eleven-two) (1 , tt)))

    module Chart = M.With (π'-comm 10 {A = S₊∙ 3}) B.four
      survives twice x (detects x hx) different

    abstract
      cases : Cases
      cases = Chart.classify (double x)

    -- With a specified lift and its double, these are actual marked
    -- equivalences. The inverse images of b are (1,0) and 2.
    split : pos 2 ℤ[ A ]· x ≡ 1π' 12 → Split
    split = Chart.Binary.equivalence

    cyclic : pos 2 ℤ[ A ]· x ≡ b → Cyclic
    cyclic = Chart.Double.equivalence

  abstract
    classify : Cases
    classify = T.rec M.unique (λ { (x , e) → Lift.cases x e }) realizes

abstract
  classify : (n : ℕ) → Exponent (pow2 n) A → Cases
  classify n kill = T.rec M.unique (λ { (h , p) → On.classify h p n kill }) Pairs.extension

module Transfer (G : Group₀) (a : fst G) (L R : Group₀)
   (h : GroupEquiv G L) (q : GroupEquiv (DirProd Four.C₂ G) R) where
  open Four using (C₂; K; C₄)
  private module Generic = Four.Mark G a
  -- Transfer a single choice of coordinates along both Hopf comparisons.
  -- The two other cells use exactly the same order-four factor.
  record Charts (C : Group₀) (i : fst C) : Type₀ where
    field
      twelve-three : GroupEquiv C G
      mark : fst (fst twelve-three) i ≡ a
      twelve-two : GroupEquiv C L
      thirteen-four : GroupEquiv (DirProd C₂ C) R
      complex : (x : fst C) → fst (fst twelve-two) x ≡
        fst (fst h) (fst (fst twelve-three) x)
      quaternionic : (u : fst C₂) (x : fst C) → fst (fst thirteen-four) (u , x) ≡
        fst (fst q) (u , fst (fst twelve-three) x)

  charts : {C : Group₀} (i : fst C) (e : GroupEquiv C G) → fst (fst e) i ≡ a → Charts C i
  Charts.twelve-three (charts i e r) = e
  Charts.mark (charts i e r) = r
  Charts.twelve-two (charts i e r) = compGroupEquiv e h
  Charts.thirteen-four (charts i e r) =
    compGroupEquiv (GroupEquivDirProd idGroupEquiv e) q
  Charts.complex (charts i e r) x = refl
  Charts.quaternionic (charts i e r) u x = refl

  SplitCharts = Charts K ((1 , tt) , (0 , tt))
  CyclicCharts = Charts C₄ (2 , tt)
  Together = T.∥ SplitCharts ∥₁ ⊎ T.∥ CyclicCharts ∥₁

  transfer : Generic.Cases → Together
  transfer (inl s) = inl (T.map (λ { (e , r) → charts {C = K} ((1 , tt) , (0 , tt)) e r }) s)
  transfer (inr c) = inr (T.map (λ { (e , r) → charts {C = C₄} (2 , tt) e r }) c)

open Transfer A b (π'Gr 11 (S₊∙ 2)) (π'Gr 12 (S₊∙ 4))
  Next.twelve-two Next.thirteen-four public

together : (n : ℕ) → Exponent (pow2 n) A → Together
together n kill = transfer (classify n kill)
