{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowSpan24. All five degree-nine words are covered.
module StemSeven.HighWords where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (fzero; fsuc)
open import Cubical.Data.Fin.Properties using (isContrFin1)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; isInjective→isMono)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates as Cases
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red

import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import StemSeven.HighFirstStage as First

open Sq using (SqRed⁺; SqRed⁺-natural)

module Initial where
  module I = First.I using (coordinates; coordinate; observations; other-degree; module S; module C)
  K = EM∙ ℤ/2 20
  Product = EM.EMProduct I.coordinates
  fundamental : coHomRed 20 ℤ/2 K
  fundamental = ST.∣ idfun∙ K ∣₂
  read : I.C.Cofiber →∙ K
  read = I.coordinate ∘∙ I.S.layer-evaluation
  module F29 = Fun.Functor ℤ/2 29
  module Range = Conn.StageConnectivity.Range I.observations 19 19
    (isConnectedSubtr 20 1 (sphereConnected 20))
    (λ _ → 0 , refl) (λ _ → 0 , refl) (λ _ → 18 , refl)
    using (layer-cohomology-equivalence; layer-cohomology-is-actual-pullback)
  abstract
    layer-chart : coHomRed 29 ℤ/2 Product ≃ coHomRed 29 ℤ/2 I.C.Cofiber
    layer-chart = Range.layer-cohomology-equivalence ℤ/2 29 (9 , refl) .fst
    layer-agrees : (x : coHomRed 29 ℤ/2 Product) → layer-chart .fst x ≡
      coHomFun∙ 29 I.S.layer-evaluation x
    layer-agrees = funExt⁻ (Range.layer-cohomology-is-actual-pullback ℤ/2 29 (9 , refl))
  insert : K →∙ Product
  insert .fst x _ = x
  insert .snd = refl
  singleton-section : (x : coHomRed 29 ℤ/2 Product) →
    coHomFun∙ 29 I.coordinate (coHomFun∙ 29 insert x) ≡ x
  singleton-section x = F29.compose I.coordinate insert x
    ∙ F29.homotopy (insert ∘∙ I.coordinate) (idfun∙ Product)
      (λ a → funExt λ j → cong a (isContrFin1 .snd j)) x ∙ F29.identity Product x

  represents : (x : coHomRed 29 ℤ/2 I.C.Cofiber) →
    Σ[ z ∈ coHomRed 29 ℤ/2 K ] coHomFun∙ 29 read z ≡ x
  represents x = coHomFun∙ 29 insert z ,
    sym (F29.compose I.S.layer-evaluation I.coordinate (coHomFun∙ 29 insert z))
    ∙ cong (coHomFun∙ 29 I.S.layer-evaluation) (singleton-section z)
    ∙ sym (layer-agrees z) ∙ secEq layer-chart x
    where z = invEq layer-chart x

  restriction-vanishes : (x : coHomRed 28 ℤ/2 (S₊∙ 20)) →
    coHomFun∙ 28 I.S.projection x ≡ 0ₕ∙ 28
  restriction-vanishes x = cong (coHomFun∙ 28 I.S.projection)
    (I.other-degree 27 (λ p → <→≢ (7 , refl) (sym p)) x)
    ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} 28 I.S.projection .snd)

  module W = Red.At K using (module Data)
  pull = coHomFun∙ {G = ℤ/2} 29 read
  pull-fundamental : coHomFun∙ 20 read fundamental ≡ First.u
  pull-fundamental = cong ST.∣_∣₂ (∘∙-idʳ read)

  pull-six-two-one : pull (SqRed⁺ 23 6 (SqRed⁺ 21 2 (SqRed⁺ 20 1 fundamental))) ≡ (SqRed⁺ 23 6 (SqRed⁺ 21 2 (SqRed⁺ 20 1 First.u)))
  pull-six-two-one = SqRed⁺-natural 23 6 read (SqRed⁺ 21 2 (SqRed⁺ 20 1 fundamental))
    ∙ cong (SqRed⁺ 23 6) (SqRed⁺-natural 21 2 read (SqRed⁺ 20 1 fundamental)
    ∙ cong (SqRed⁺ 21 2) (SqRed⁺-natural 20 1 read fundamental
    ∙ cong (SqRed⁺ 20 1) (pull-fundamental)))

  pull-six-three : pull (SqRed⁺ 23 6 (SqRed⁺ 20 3 fundamental)) ≡ (SqRed⁺ 23 6 (SqRed⁺ 20 3 First.u))
  pull-six-three = SqRed⁺-natural 23 6 read (SqRed⁺ 20 3 fundamental)
    ∙ cong (SqRed⁺ 23 6) (SqRed⁺-natural 20 3 read fundamental
    ∙ cong (SqRed⁺ 20 3) (pull-fundamental))

  pull-seven-two : pull (SqRed⁺ 22 7 (SqRed⁺ 20 2 fundamental)) ≡ (SqRed⁺ 22 7 (SqRed⁺ 20 2 First.u))
  pull-seven-two = SqRed⁺-natural 22 7 read (SqRed⁺ 20 2 fundamental)
    ∙ cong (SqRed⁺ 22 7) (SqRed⁺-natural 20 2 read fundamental
    ∙ cong (SqRed⁺ 20 2) (pull-fundamental))

  pull-eight-one : pull (SqRed⁺ 21 8 (SqRed⁺ 20 1 fundamental)) ≡ (SqRed⁺ 21 8 (SqRed⁺ 20 1 First.u))
  pull-eight-one = SqRed⁺-natural 21 8 read (SqRed⁺ 20 1 fundamental)
    ∙ cong (SqRed⁺ 21 8) (SqRed⁺-natural 20 1 read fundamental
    ∙ cong (SqRed⁺ 20 1) (pull-fundamental))

  pull-nine : pull (SqRed⁺ 20 9 fundamental) ≡ (SqRed⁺ 20 9 First.u)
  pull-nine = SqRed⁺-natural 20 9 read fundamental
    ∙ cong (SqRed⁺ 20 9) (pull-fundamental)

  strip : (p : 29 ≡ 29) (x : coHomRed 29 ℤ/2 K) →
    subst (λ d → coHomRed d ℤ/2 K) p x ≡ x
  strip p x = cong (λ e → subst (λ d → coHomRed d ℤ/2 K) e x) (isSetℕ 29 29 p refl)
    ∙ substRefl x

  module Odd where
    module E = Raw.At I.C.Cofiber using (embed; faithful; word-agrees)
    module T = Total.Construction (typ I.C.Cofiber) using (total)
    module A = AbGroupStr (T.total .snd)
    module O = Adem.Construction (typ I.C.Cofiber) using (action)
    module C = Check.At.With T.total O.action (Exp.At.double-zero (typ I.C.Cofiber))
      (E.embed 20 .fst First.u) using (value; read; sound)
    word-agreement : (w v : Words.Word) →
      Check.normal-parity 2 (w ∷ []) ≡ Check.normal-parity 2 (v ∷ []) → C.value w ≡ C.value v
    word-agreement w v p = sym (A.+IdR (C.value w)) ∙ sym (C.sound 2 (w ∷ []))
      ∙ cong C.read p ∙ C.sound 2 (v ∷ []) ∙ A.+IdR (C.value v)
    six-three : (SqRed⁺ 23 6 (SqRed⁺ 20 3 First.u)) ≡ (SqRed⁺ 23 6 (SqRed⁺ 22 1 (SqRed⁺ 20 2 First.u)))
    six-three = E.faithful 29 _ _ (E.word-agrees 20 (6 ∷ 3 ∷ []) First.u
      ∙ word-agreement (6 ∷ 3 ∷ []) (6 ∷ 1 ∷ 2 ∷ []) refl
      ∙ sym (E.word-agrees 20 (6 ∷ 1 ∷ 2 ∷ []) First.u))

    nine : (SqRed⁺ 20 9 First.u) ≡ (SqRed⁺ 28 1 (SqRed⁺ 20 8 First.u))
    nine = E.faithful 29 _ _ (E.word-agrees 20 (9 ∷ []) First.u
      ∙ word-agreement (9 ∷ []) (1 ∷ 8 ∷ []) refl
      ∙ sym (E.word-agrees 20 (1 ∷ 8 ∷ []) First.u))

module At (r : First.Stage.R.RealizationData) where
  open Initial
  module F = First.Stage.R.Chosen r using (module S; module C; layer-generator; differential-on-generator)
  module Connecting = LES.Sequence I.S.projection ℤ/2 28
    using (connecting; connecting-injective-if-restriction-zero)
  module D = LC.Differential F.S.projection I.S.projection ℤ/2 28 using (differential)
  module Layers = Sq.Layers F.S.projection I.S.projection using (Sq-layer-differential)
  module Source = AbGroupStr (coHomRedGr 28 ℤ/2 F.C.Cofiber .snd)
  module Target = AbGroupStr (coHomRedGr 29 ℤ/2 I.C.Cofiber .snd)
  Covered : coHomRed 29 ℤ/2 I.C.Cofiber → Type₀
  Covered = isInIm D.differential

  six-two-one : Covered (SqRed⁺ 23 6 (SqRed⁺ 21 2 (SqRed⁺ 20 1 First.u)))
  six-two-one = PT.∣ (SqRed⁺ 22 6 (SqRed⁺ 20 2 (F.layer-generator fzero))) ,
    sym (Layers.Sq-layer-differential 22 6 (SqRed⁺ 20 2 (F.layer-generator fzero)))
    ∙ cong (SqRed⁺ 23 6) (sym (Layers.Sq-layer-differential 20 2 (F.layer-generator fzero))
    ∙ cong (SqRed⁺ 21 2) (F.differential-on-generator fzero)) ∣₁

  six-three : Covered (SqRed⁺ 23 6 (SqRed⁺ 20 3 First.u))
  six-three = PT.∣ (SqRed⁺ 22 6 (SqRed⁺ 21 1 (F.layer-generator (fsuc fzero)))) ,
    sym (Layers.Sq-layer-differential 22 6 (SqRed⁺ 21 1 (F.layer-generator (fsuc fzero))))
    ∙ cong (SqRed⁺ 23 6) (sym (Layers.Sq-layer-differential 21 1 (F.layer-generator (fsuc fzero)))
    ∙ cong (SqRed⁺ 22 1) (F.differential-on-generator (fsuc fzero))) ∙ sym Odd.six-three ∣₁

  seven-two : Covered (SqRed⁺ 22 7 (SqRed⁺ 20 2 First.u))
  seven-two = PT.∣ (SqRed⁺ 21 7 (F.layer-generator (fsuc fzero))) ,
    sym (Layers.Sq-layer-differential 21 7 (F.layer-generator (fsuc fzero)))
    ∙ cong (SqRed⁺ 22 7) (F.differential-on-generator (fsuc fzero)) ∣₁

  eight-one : Covered (SqRed⁺ 21 8 (SqRed⁺ 20 1 First.u))
  eight-one = PT.∣ (SqRed⁺ 20 8 (F.layer-generator fzero)) ,
    sym (Layers.Sq-layer-differential 20 8 (F.layer-generator fzero))
    ∙ cong (SqRed⁺ 21 8) (F.differential-on-generator fzero) ∣₁

  nine : Covered (SqRed⁺ 20 9 First.u)
  nine = PT.∣ (SqRed⁺ 27 1 (F.layer-generator (fsuc (fsuc (fsuc fzero))))) ,
    sym (Layers.Sq-layer-differential 27 1 (F.layer-generator (fsuc (fsuc (fsuc fzero)))))
    ∙ cong (SqRed⁺ 28 1) (F.differential-on-generator (fsuc (fsuc (fsuc fzero)))) ∙ sym Odd.nine ∣₁

  WordCovered : Words.Word → Type₀
  WordCovered w = (p : Words.degree w ≡ 9) → Covered (pull (W.Data.word 20 w fundamental 9 p))

  AllCovered : List Words.Word → Type₀
  AllCovered [] = Unit
  AllCovered (w ∷ ws) = WordCovered w × AllCovered ws

  select : {w : Words.Word} {ws : List Words.Word} → Cases.Member w ws → AllCovered ws → WordCovered w
  select Cases.here all = fst all
  select (Cases.next m) all = select m (snd all)

  listed : AllCovered (Cases.candidates 9 9 18)
  listed =
    (λ p → subst Covered
      (sym (cong pull (strip (Red.output-degree 20 (6 ∷ 2 ∷ 1 ∷ []) ∙ cong (20 +_) p)
        (SqRed⁺ 23 6 (SqRed⁺ 21 2 (SqRed⁺ 20 1 fundamental)))) ∙ pull-six-two-one)) six-two-one) ,
    (λ p → subst Covered
      (sym (cong pull (strip (Red.output-degree 20 (6 ∷ 3 ∷ []) ∙ cong (20 +_) p)
        (SqRed⁺ 23 6 (SqRed⁺ 20 3 fundamental))) ∙ pull-six-three)) six-three) ,
    (λ p → subst Covered
      (sym (cong pull (strip (Red.output-degree 20 (7 ∷ 2 ∷ []) ∙ cong (20 +_) p)
        (SqRed⁺ 22 7 (SqRed⁺ 20 2 fundamental))) ∙ pull-seven-two)) seven-two) ,
    (λ p → subst Covered
      (sym (cong pull (strip (Red.output-degree 20 (8 ∷ 1 ∷ []) ∙ cong (20 +_) p)
        (SqRed⁺ 21 8 (SqRed⁺ 20 1 fundamental))) ∙ pull-eight-one)) eight-one) ,
    (λ p → subst Covered
      (sym (cong pull (strip (Red.output-degree 20 (9 ∷ []) ∙ cong (20 +_) p)
        (SqRed⁺ 20 9 fundamental)) ∙ pull-nine)) nine) ,
    tt

  abstract
    word-covered : (w : Words.Word) (a : Words.Admissible w) (p : Words.degree w ≡ 9)
      → Covered (pull (W.Data.word 20 w fundamental 9 p))
    word-covered w a p = select (Cases.enumerates 9 w a p) listed p
