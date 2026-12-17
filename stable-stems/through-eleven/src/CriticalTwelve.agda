{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CriticalTwelve where

-- π₂₃(S¹²) ≃ ℤ × C₅₀₄. The coordinates (H/2,E) are canonical
-- before a generator of the stable group is chosen.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.CoprimeSplit using (product)
open import ElevenStability using (Stable; eleven)
open import TwelveParity using (A; H; module W; absolute)
import TwelveHopf
import EvenHopfSplitting as Split
import ElevenComplete as C

-- Double suspension from S¹¹ is an equivalence. Stop after the
-- first suspension to obtain the unique lift with H = 0.
lift : GroupHom Stable A
lift = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv eleven)) (suspMapπ'Hom {A = S₊∙ 11} 21)

abstract
  section : (b : fst Stable) → fst W.E (fst lift b) ≡ b
  section = secEq (fst eleven)

  lift-zero : (b : fst Stable) → isInKer H (fst lift b)
  lift-zero = Split.period-zero (compGroupHom lift H) 503 C.period

private
  module J = Split.Split H W.E W.square absolute TwelveHopf.parity
    W.square-suspends-to-zero W.kernel→multiple lift section lift-zero

open J public using (half; twice-half; free; free-sign; free-H; free-E; unique;
  coordinates; free-point; section-point)

Factors = DirProd ℤGroup (ℤGroup/ 504)

chart : C.Candidate → C.Root → GroupEquiv Factors A
chart d w = compGroupEquiv (product idGroupEquiv (C.chart d w)) (invGroupEquiv coordinates)

classified : T.∥ GroupEquiv Factors A ∥₁
classified = T.rec T.squash₁ (λ d → T.map (chart d) C.roots) C.exists

abstract
  at-free : (d : C.Candidate) (w : C.Root) →
    fst (fst (chart d w)) (pos 1 , (0 , tt)) ≡ free
  at-free d w = cong (invEq (fst coordinates))
    (≡-× refl (IsGroupHom.pres1 (snd (C.chart d w))) ∙ sym free-point)
    ∙ retEq (fst coordinates) free

  at-finite : (d : C.Candidate) (w : C.Root) →
    fst (fst (chart d w)) (pos 0 , (1 , tt)) ≡ fst lift (C.generator d w)
  at-finite d w = cong (invEq (fst coordinates))
    (≡-× refl (C.one d w) ∙ sym (section-point (C.generator d w)))
    ∙ retEq (fst coordinates) (fst lift (C.generator d w))

  formula : (d : C.Candidate) (w : C.Root) (k : ℤ) (i : fst (ℤGroup/ 504)) →
    fst (fst coordinates) (fst (fst (chart d w)) (k , i)) ≡ (k , fst (fst (C.chart d w)) i)
  formula d w k i = secEq (fst coordinates) (k , fst (fst (C.chart d w)) i)
