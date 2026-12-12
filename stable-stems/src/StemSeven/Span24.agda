{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowSpan24 for the enlarged observation stage.
module StemSeven.Span24 where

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
import HopfInvariantOne.Geometry.StableWordInduction as WordInduction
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
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import StemSeven.HighFirstStage as First

open Sq using (SqRed⁺; SqRed⁺-natural)

private
  module I = First.I using (coordinates; coordinate; observations; other-degree; module S; module C)
  K = EM∙ ℤ/2 20
  Product = EM.EMProduct I.coordinates
  fundamental : coHomRed 20 ℤ/2 K
  fundamental = ST.∣ idfun∙ K ∣₂
  read : I.C.Cofiber →∙ K
  read = I.coordinate ∘∙ I.S.layer-evaluation
  module F25 = Fun.Functor ℤ/2 25
  module Range = Conn.StageConnectivity.Range I.observations 19 19
    (isConnectedSubtr 20 1 (sphereConnected 20))
    (λ _ → 0 , refl) (λ _ → 0 , refl) (λ _ → 18 , refl)
    using (layer-cohomology-equivalence; layer-cohomology-is-actual-pullback)
  abstract
    layer-chart : coHomRed 25 ℤ/2 Product ≃ coHomRed 25 ℤ/2 I.C.Cofiber
    layer-chart = Range.layer-cohomology-equivalence ℤ/2 25 (13 , refl) .fst
    layer-agrees : (x : coHomRed 25 ℤ/2 Product) → layer-chart .fst x ≡
      coHomFun∙ 25 I.S.layer-evaluation x
    layer-agrees = funExt⁻ (Range.layer-cohomology-is-actual-pullback ℤ/2 25 (13 , refl))
  insert : K →∙ Product
  insert .fst x _ = x
  insert .snd = refl
  singleton-section : (x : coHomRed 25 ℤ/2 Product) →
    coHomFun∙ 25 I.coordinate (coHomFun∙ 25 insert x) ≡ x
  singleton-section x = F25.compose I.coordinate insert x
    ∙ F25.homotopy (insert ∘∙ I.coordinate) (idfun∙ Product)
      (λ a → funExt λ j → cong a (isContrFin1 .snd j)) x ∙ F25.identity Product x

  represents : (x : coHomRed 25 ℤ/2 I.C.Cofiber) →
    Σ[ z ∈ coHomRed 25 ℤ/2 K ] coHomFun∙ 25 read z ≡ x
  represents x = coHomFun∙ 25 insert z ,
    sym (F25.compose I.S.layer-evaluation I.coordinate (coHomFun∙ 25 insert z))
    ∙ cong (coHomFun∙ 25 I.S.layer-evaluation) (singleton-section z)
    ∙ sym (layer-agrees z) ∙ secEq layer-chart x
    where z = invEq layer-chart x

  restriction-vanishes : (x : coHomRed 24 ℤ/2 (S₊∙ 20)) →
    coHomFun∙ 24 I.S.projection x ≡ 0ₕ∙ 24
  restriction-vanishes x = cong (coHomFun∙ 24 I.S.projection)
    (I.other-degree 23 (λ p → <→≢ (3 , refl) (sym p)) x)
    ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} 24 I.S.projection .snd)

  module Basis = Stable.At 19 5 (14 , refl) using (Word; word)
  module W = Red.At K using (module Data)
  pull = coHomFun∙ {G = ℤ/2} 25 read
  pull-fundamental : coHomFun∙ 20 read fundamental ≡ First.u
  pull-fundamental = cong ST.∣_∣₂ (∘∙-idʳ read)

  pull-four-one : pull (SqRed⁺ 21 4 (SqRed⁺ 20 1 fundamental)) ≡
    SqRed⁺ 21 4 (SqRed⁺ 20 1 First.u)
  pull-four-one = SqRed⁺-natural 21 4 read (SqRed⁺ 20 1 fundamental)
    ∙ cong (SqRed⁺ 21 4) (SqRed⁺-natural 20 1 read fundamental)
    ∙ cong (λ x → SqRed⁺ 21 4 (SqRed⁺ 20 1 x)) pull-fundamental

  pull-five : pull (SqRed⁺ 20 5 fundamental) ≡ SqRed⁺ 20 5 First.u
  pull-five = SqRed⁺-natural 20 5 read fundamental ∙ cong (SqRed⁺ 20 5) pull-fundamental

  strip : (p : 25 ≡ 25) (x : coHomRed 25 ℤ/2 K) →
    subst (λ d → coHomRed d ℤ/2 K) p x ≡ x
  strip p x = cong (λ e → subst (λ d → coHomRed d ℤ/2 K) e x) (isSetℕ 25 25 p refl)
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
    five : SqRed⁺ 20 5 First.u ≡ SqRed⁺ 24 1 (SqRed⁺ 20 4 First.u)
    five = E.faithful 25 _ _ (E.word-agrees 20 (5 ∷ []) First.u
      ∙ word-agreement (5 ∷ []) (1 ∷ 4 ∷ []) refl
      ∙ sym (E.word-agrees 20 (1 ∷ 4 ∷ []) First.u))

module At (r : First.Stage.R.RealizationData) where
  module F = First.Stage.R.Chosen r using (module S; module C; layer-generator; differential-on-generator)
  private
    module Connecting = LES.Sequence I.S.projection ℤ/2 24
      using (connecting; connecting-injective-if-restriction-zero)
    module D = LC.Differential F.S.projection I.S.projection ℤ/2 24 using (differential)
    module Layers = Sq.Layers F.S.projection I.S.projection using (Sq-layer-differential)
    module Source = AbGroupStr (coHomRedGr 24 ℤ/2 F.C.Cofiber .snd)
    module Target = AbGroupStr (coHomRedGr 25 ℤ/2 I.C.Cofiber .snd)
    Covered : coHomRed 25 ℤ/2 I.C.Cofiber → Type₀
    Covered = isInIm D.differential

    four-one : Covered (SqRed⁺ 21 4 (SqRed⁺ 20 1 First.u))
    four-one = PT.∣ SqRed⁺ 20 4 (F.layer-generator fzero) ,
      sym (Layers.Sq-layer-differential 20 4 (F.layer-generator fzero))
      ∙ cong (SqRed⁺ 21 4) (F.differential-on-generator fzero) ∣₁

    five : Covered (SqRed⁺ 20 5 First.u)
    five = PT.∣ SqRed⁺ 23 1 (F.layer-generator (fsuc (fsuc fzero))) ,
      sym (Layers.Sq-layer-differential 23 1 (F.layer-generator (fsuc (fsuc fzero))))
      ∙ cong (SqRed⁺ 24 1) (F.differential-on-generator (fsuc (fsuc fzero))) ∙ sym Odd.five ∣₁

    WordCovered : Words.Word → Type₀
    WordCovered w = (p : Words.degree w ≡ 5) → Covered (pull (W.Data.word 20 w fundamental 5 p))

    AllCovered : List Words.Word → Type₀
    AllCovered [] = Unit
    AllCovered (w ∷ ws) = WordCovered w × AllCovered ws

    select : {w : Words.Word} {ws : List Words.Word} → Cases.Member w ws → AllCovered ws → WordCovered w
    select Cases.here all = fst all
    select (Cases.next m) all = select m (snd all)

    listed : AllCovered (Cases.candidates 5 5 10)
    listed =
      (λ p → subst Covered
        (sym (cong pull (strip (Red.output-degree 20 (4 ∷ 1 ∷ []) ∙ cong (20 +_) p)
          (SqRed⁺ 21 4 (SqRed⁺ 20 1 fundamental))) ∙ pull-four-one)) four-one) ,
      (λ p → subst Covered
        (sym (cong pull (strip (Red.output-degree 20 (5 ∷ []) ∙ cong (20 +_) p)
          (SqRed⁺ 20 5 fundamental)) ∙ pull-five)) five) , tt

    word-covered : (i : Basis.Word) → Covered (pull (Basis.word i))
    word-covered (w , admissible , same) = select (Cases.enumerates 5 w admissible same) listed same

    covers-em : (x : coHomRed 25 ℤ/2 K) → Covered (pull x)
    covers-em = WordInduction.At.IntoImage.covers 19 5 (14 , refl)
      D.differential (coHomHom∙ 25 read) (λ w p a → word-covered (w , a , p))

    covers-layer : isSurjective D.differential
    covers-layer x = subst Covered (snd (represents x)) (covers-em (fst (represents x)))

  abstract
    span : isSurjective (coHomHom∙ {G = ℤ/2} 24 F.C.quotient)
    span y = PT.map (λ { (z , p) → z , isInjective→isMono Connecting.connecting
      (Connecting.connecting-injective-if-restriction-zero restriction-vanishes)
      {x = coHomFun∙ 24 F.C.quotient z} {y = y} p })
      (covers-layer (Connecting.connecting .fst y))
