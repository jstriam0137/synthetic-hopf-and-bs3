{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthCubeInvolution where

-- Choose the preimage of w₉ν₁₇ with double w₆ν₁₁². A further
-- multiplication by ν kills this double by the ninth-stem test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import SuspensionComposition using (iterate; module Post)
open import SixHopfParity using (module L)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import FourteenthFiveDescent using (A; H)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import LowProducts using (ν; ν·ν)
open import EleventhDescent using (B; E₅)
import NineNu
import MuProduct as Mu
import SixRestriction as R
import SixJames
import SixFourthFibre
import TenthDescent
import StemSeven.EtaPre as Pre
import SixNuLift
import WhiteheadPostNine
open import SixthCriterion using (wν²)
open import SixthImage using (module W)
open import ThreeByThree using (Period)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν²)
open IsGroupHom
open S using (∣_∣₂)

rise = iterate 16 5 3
pre = Pre.With.At.by (ν 11) (S₊∙ 6)

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixFourthFibre.On h p using (module F; module D; module G; module Range)
  module Edge = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 14
  read = L.H h 15
  e = fst (sixth-stem 3)

  private
    abstract
      acyclic : All G.fib 15
      acyclic U = down U 15 (down U 16 (down U 17
        (fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 18
          (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
            U 19 (Range.C.embedding U 20 (Range.through U)))) (pt F.fib))))

      small : isContr (π' 15 G.fib)
      small = detect 14 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      exact : (x : fst B) → isInKer read x → isInIm E₅ x
      exact x q = subst (isInIm E₅) (Iso.sec (fst (L.Source.adj 15)) x)
        (Edge.factor small (fst (L.Source.down 15) x)
          (isoFunInjective (fst (L.Target.adj 15)) _ _
            (q ∙ sym (pres1 (snd (L.Target.up 15))))))

  module With (z : fst B) (t : fst rise z ≡ NineNu.wν) where
    abstract
      mark : fst read z ≡ fst e (1 , tt)
      mark = choose (invEq e (fst read z)) (secEq e _)
        where
        choose : (i : _) → fst e i ≡ fst read z → fst read z ≡ fst e (1 , tt)
        choose (0 , _) q = Empty.rec (NineNu.separate (T.map (λ { (v , r) → v ,
          cong (fst rise) r ∙ t }) (exact z (sym q ∙ pres1 (snd (sixth-stem 3))))))
        choose (1 , _) q = sym q
        choose (2 , ())

      cube : fst (H h) (fst pre z) ≡ Mu.ν³
      cube = L.Right.natural 18 15 (ν 11) h z
        ∙ cong (S.map (_∘∙ ν 12)) (mark ∙ sixth-stem-at-one 3 ∙ sym (ν·ν 3))
        ∙ cong ∣_∣₂ (∘∙-assoc (ν 6) (ν 9) (ν 12))

  abstract
    twice : (v : fst B) → (pos 2 ℤ[ B ]· v) ≡ wν² → Period 2 A (fst pre v)
    twice v e = sym (homPresℤ· pre v (pos 2)) ∙ cong (fst pre) e
      ∙ cong ∣_∣₂ (∘∙-assoc W.w (Stem.suspend 6 ν² 3) (ν 12))
      ∙ WhiteheadPostNine.vanishes ∣ Stem.suspend 6 ν² 3 ∘∙ ν 12 ∣₂

    realize : T.∥ Σ[ v ∈ fst A ] (fst (H h) v ≡ Mu.ν³) × Period 2 A v ∥₁
    realize = T.map (λ { (v , t , e) → fst pre v , With.cube v t , twice v e })
      SixNuLift.exists
