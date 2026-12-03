{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.EdgeFirstLineIndices where

-- Degree-one count vectors in the May tridegree rectangle have at
-- most one nonzero entry. Its actual internal degree determines it.
-- At degree 2^m it exists precisely at May weight one.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorWordCounts as C
import HopfInvariantOne.Algebra.RectangularAtomicGrading as G
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flat
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Bounds
import HopfInvariantOne.Algebra.BinaryEdgeDegrees as Edge
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)

module At (d : ℕ) where
  private
    r = d · d
    box = Flat.Rectangle.indices d d
    cost = G.Construction.Graded.cost-index d d
    wt = G.Construction.May.cost-index d d
    one : F.Fin r → E.Index r
    one i = C.Construction.count r 1 (i , tt)

  coordinates : F.Fin r → ℕ × ℕ
  coordinates i = F.toℕ (invEq box i .fst) , F.toℕ (invEq box i .snd)

  coord-injective : (i j : F.Fin r) → coordinates i ≡ coordinates j → i ≡ j
  coord-injective i j p = sym (secEq box i)
    ∙ cong (box .fst) (cong₂ _,_ (FP.inj-toℕ (cong fst p)) (FP.inj-toℕ (cong snd p)))
    ∙ secEq box j

  cost-injective : (i j : F.Fin r) → cost i ≡ cost j → i ≡ j
  cost-injective i j p = coord-injective i j (cong₂ _,_ (pair .fst) (pair .snd))
    where pair = Edge.degree-injective (coordinates i .fst) (coordinates i .snd) (coordinates j .fst) (coordinates j .snd) p

  measurement : (f : F.Fin r → ℕ) (i : F.Fin r) → G.sumCounts r f (one i) ≡ f i
  measurement f i = G.counts-word r 1 f (i , tt) ∙ Nat.+-zero _

  Fits : (w : ℕ) → E.Index r → Type₀
  Fits w a = (E.degree r a ≡ 1) × (G.sumCounts r cost a ≡ d) × (G.sumCounts r wt a ≡ w)
  Index : ℕ → Type₀
  Index w = Σ[ a ∈ E.Index r ] Fits w a
  fits-prop : (w : ℕ) (a : E.Index r) → isProp (Fits w a)
  fits-prop w a = isProp× (Nat.isSetℕ _ _) (isProp× (Nat.isSetℕ _ _) (Nat.isSetℕ _ _))

  atom : (w : ℕ) → Index w → F.Fin r
  atom w (a , len , eq) = C.Construction.representative r 1 (a , len) .fst .fst
  represented : (w : ℕ) (a : Index w) → one (atom w a) ≡ a .fst
  represented w (a , len , eq) = C.Construction.representative r 1 (a , len) .snd
  actual-cost : (w : ℕ) (a : Index w) → cost (atom w a) ≡ d
  actual-cost w a = sym (measurement cost (atom w a)) ∙ cong (G.sumCounts r cost) (represented w a) ∙ a .snd .snd .fst
  actual-weight : (w : ℕ) (a : Index w) → wt (atom w a) ≡ w
  actual-weight w a = sym (measurement wt (atom w a)) ∙ cong (G.sumCounts r wt) (represented w a) ∙ a .snd .snd .snd
  unique : (w : ℕ) → isProp (Index w)
  unique w a b = Σ≡Prop (fits-prop w)
    (sym (represented w a) ∙ cong one (cost-injective (atom w a) (atom w b) (actual-cost w a ∙ sym (actual-cost w b))) ∙ represented w b)

  one-index : (w : ℕ) (i : F.Fin r) → cost i ≡ d → wt i ≡ w → Index w
  one-index w i deg wei = one i , C.Construction.count-degree r 1 (i , tt) , (measurement cost i ∙ deg) , (measurement wt i ∙ wei)

module Power (m : ℕ) where
  private
    d = twoPower m
    box = Flat.Rectangle.indices d d
    module B = At d
    start = FP.fromℕ' d m (Bounds.degree-below-power m)
    row = FP.fromℕ' d 0 (Bounds.twoPower-positive m)
    index = box .fst (row , start)
    coords : B.coordinates index ≡ (0 , m)
    coords = cong (λ z → F.toℕ (z .fst) , F.toℕ (z .snd)) (retEq box (row , start))
      ∙ cong₂ _,_ (FP.toFromId' d 0 (Bounds.twoPower-positive m)) (FP.toFromId' d m (Bounds.degree-below-power m))
    may : ℕ × ℕ → ℕ
    may (j , t) = suc (j + j) · 1

  weight-one : (w : ℕ) → B.Index w → w ≡ 1
  weight-one w a = sym (B.actual-weight w a) ∙ cong may
    (Edge.only-power-edge (B.coordinates i .fst) (B.coordinates i .snd) m (B.actual-cost w a))
    where i = B.atom w a

  empty-above : (p : ℕ) → B.Index (suc (suc p)) → ⊥
  empty-above p a = Nat.snotz (Nat.injSuc (weight-one _ a))

  survivor : B.Index 1
  survivor = B.one-index 1 index (cong Edge.edgeDegree coords ∙ Edge.power-edge m) (cong may coords)

  contractible : isContr (B.Index 1)
  contractible = survivor , B.unique 1 survivor
