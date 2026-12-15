{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineProducts where

module Quaternionic where
  -- The quaternionic axis of the four binary coordinates suspends to ν³.
  -- First identify the marked element of π₁₃(S⁷) by suspending it once.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import CayleyDicksonPointedProjection using (projection-pointed)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import MarkedSixth using (nonzero; ν²)
  open import StableStems.Range using (module Stem)
  open import UnstableClient using (module Q; thirteen-seven)
  open import MuClassification using (C₂; K; Candidate; with-representative; module Charts)
  open import FiveClassification using (at-four; at-five; E₄)
  open import HopfCoordinates using (at-nine; from-six)
  open import SplitKernel using (a₁)
  open import NineKernel using (stable)
  open import SuspensionComposition using (iterate; module Post)
  open import SpectrumCharts using (module Products)
  import FiveCoextensionNu as Nu
  import NineSpectrumEta as Eta
  import NineSpectrumToda as Toda
  import NineSpectrum
  import NuBar as N
  import LowProducts as P

  private
    open IsGroupHom
    module A = Nu.For (fst (suspMap 6 projection-pointed))
    module U = GroupStr (snd (π'Gr 12 (S₊∙ 4)))
    module Six = Stem 6
    E = suspMapπ'Hom {A = S₊∙ 7} 12
    E₃ = suspMapπ'Hom {A = S₊∙ 3} 11
    e = fst thirteen-seven
    z = GroupStr.1g (snd K)
    base = Q.post 11

    abstract
      detected : ST.∣ A.a ∣₂ ≡ 1π' 13 → Empty.⊥
      detected p = nonzero (sym (cong ST.∣_∣₂ A.marked) ∙ cong (fst E) p ∙ pres1 (snd E))

      mark : fst e (1 , tt) ≡ ST.∣ A.a ∣₂
      mark = choose (invEq e ST.∣ A.a ∣₂) (secEq e ST.∣ A.a ∣₂)
        where
        choose : (i : fst C₂) → fst e i ≡ ST.∣ A.a ∣₂ → fst e (1 , tt) ≡ ST.∣ A.a ∣₂
        choose = ℤ/2-elim {A = λ i → fst e i ≡ ST.∣ A.a ∣₂ → fst e (1 , tt) ≡ ST.∣ A.a ∣₂}
          (λ p → Empty.rec (detected (sym p ∙ pres1 (snd thirteen-seven)))) (λ p → p)

      on-four : (c : Candidate) → fst (fst (at-four c)) a₁ ≡ ST.∣ projection-pointed ∘∙ A.a ∣₂
      on-four c = let t = fst (with-representative c)
                      u = Charts.twelve-three t
        in Charts.quaternionic t (1 , tt) z ∙ Q.formula 11 (fst e (1 , tt)) (fst (fst u) z)
          ∙ cong₂ U._·_ (cong (fst base) mark)
              (cong (fst E₃) (pres1 (snd u)) ∙ pres1 (snd E₃))
          ∙ U.·IdR _

    abstract
      on-five : (c : Candidate) → fst (fst (at-five c)) a₁ ≡ ST.∣ P.ν 0 ∘∙ ν² ∣₂
      on-five c = cong (fst E₄) (on-four c) ∙ cong ST.∣_∣₂
        (suspend-composite-at 6 12 projection-pointed A.a ∙ cong (P.ν 0 ∘∙_) A.marked)

      up : (x : fst (Stem.G 8 0)) → Eta.right-η x ≡
        fst (suspMapπ'Hom {A = S₊∙ 10} 18) (ST.map (_∘∙ P.η 15) x)
      up = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (sym (suspend-composite-at 17 18 f (P.η 15)))

      tower : (c : Candidate) → fst stable (fst (fst (at-nine c)) ((0 , tt) , a₁))
        ≡ ST.∣ P.ν 6 ∘∙ Six.suspend ν² 6 ∣₂
      tower c = cong (fst stable) (from-six c a₁)
        ∙ cong (fst (iterate 13 4 6)) (on-five c)
        ∙ Post.natural 13 7 4 (P.ν 0) 6 ST.∣ ν² ∣₂

      slide : Eta.right-η N.ν̄ ≡ ST.∣ P.ν 6 ∘∙ Six.suspend ν² 6 ∣₂
      slide = up N.ν̄ ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 10} 18)) Toda.ν̄η
        ∙ cong ST.∣_∣₂ (suspend-composite-at 12 18 (P.ν 5) (Six.suspend ν² 5))

  abstract
    q : (c : Candidate) → fst stable (fst (fst (at-nine c)) ((0 , tt) , a₁)) ≡ Eta.right-η N.ν̄
    q c = tower c ∙ sym slide

    spectrum : (c : Candidate) → Products.image 9 0
      (fst stable (fst (fst (at-nine c)) ((0 , tt) , a₁))) ≡ NineSpectrum.ν³
    spectrum c = cong (Products.image 9 0)
      (tower c ∙ cong (ST.map (P.ν 6 ∘∙_)) (sym (P.ν·ν 6)))

module Complex where
  -- The second surviving coordinate is η times the stabilized bottom
  -- class from π₁₁(S³). A lift through the literal Hopf map identifies
  -- this composite independently of the equivalence used to chart S².
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
  import Cubical.HITs.PropositionalTruncation as PT
  open import UnstableClient using (module Q; thirteen-seven)
  open import HopfLiftDesuspension using (lift-over-sphere)
  open import StableStems.Range using (module Stem)
  open import LowClassification using (generator; eleven-three; eleven-two)
  open import MuClassification using (C₂; Candidate; with-representative; module Charts)
  open import FiveClassification using (at-four)
  open import HopfCoordinates using (at-nine; from-six)
  open import SplitKernel using (a₂; a₃)
  open import NineKernel using (stable)
  open import SuspensionComposition using (iterate; module Post)
  import NineGeometricKernel as K
  import NineSpectrumEta as Eta

  open import Epsilon using (ε)

  private
    open IsGroupHom
    module A = GroupStr (snd (π'Gr 12 (S₊∙ 4)))
    f = π'∘∙Hom 10 HopfMap
    d = fst eleven-three
    h = fst (fst eleven-two) (1 , tt)
    E = suspMapπ'Hom {A = S₊∙ 3} 11

    abstract
      lift : (x : fst K.B) → isInIm f x
      lift = T.elim (λ _ → isProp→isSet PT.squash₁) λ u →
        let v , p = lift-over-sphere 8 u in PT.∣ T.∣ v ∣₂ , cong T.∣_∣₂ p ∣₁

      hopf : h ≡ fst f generator
      hopf = PT.rec (T.squash₂ _ _) (λ { (v , p) →
        decide (invEq d v) (cong (fst f) (secEq d v) ∙ p) }) (lift h)
        where
        decide : (b : fst C₂) → fst f (fst d b) ≡ h → h ≡ fst f generator
        decide = ℤ/2-elim {A = λ b → fst f (fst d b) ≡ h → h ≡ fst f generator}
          (λ p → Empty.rec (K.survives (cong (fst K.E)
            (sym p ∙ cong (fst f) (pres1 (snd eleven-three)) ∙ pres1 (snd f))
            ∙ pres1 (snd K.E)))) sym

      low : (c : Candidate) (x : fst MuClassification.K) →
        fst (fst (at-four c)) ((0 , tt) , x) ≡
        fst E (fst (fst (Charts.twelve-three (fst (with-representative c)))) x)
      low c x = let t = fst (with-representative c)
                    u = Charts.twelve-three t
        in Charts.quaternionic t (0 , tt) x
          ∙ Q.formula 11 (fst (fst thirteen-seven) (0 , tt)) (fst (fst u) x)
          ∙ cong (A._· fst E (fst (fst u) x))
            (cong (fst (Q.post 11)) (pres1 (snd thirteen-seven)) ∙ pres1 (snd (Q.post 11)))
          ∙ A.·IdL _

      bottom : (c : Candidate) → fst (fst (at-four c)) a₂ ≡ fst E (fst K.E (fst f generator))
      bottom c = low c ((1 , tt) , (0 , tt))
        ∙ cong (fst E) (Charts.mark (fst (with-representative c)) ∙ cong (fst K.E) hopf)

  abstract
    b : (c : Candidate) → fst stable (fst (fst (at-nine c)) ((0 , tt) , a₂)) ≡ Eta.right-η ε
    b c = cong (fst stable) (from-six c a₂)
      ∙ cong (fst (iterate 12 3 7)) (bottom c)
      ∙ Post.natural 10 2 1 HopfMap 9 generator ∙ Eta.commute ε

    mu : (c : Candidate) → fst stable (fst (fst (at-nine c)) ((0 , tt) , a₃))
      ≡ fst (iterate 11 2 8) T.∣ MuClassification.Candidate.μ₃ c ∣₂
    mu c = cong (fst stable) (from-six c a₃)
      ∙ cong (fst (iterate 12 3 7)) (low c ((0 , tt) , (1 , tt))
      ∙ cong (fst E) (snd (with-representative c)))

-- Precomposition by η on both stable eight-stem axes, together
-- with the extra unstable generator on S⁹, fixes the change of basis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import MuClassification using (C₂; Candidate; exists)
open import SplitKernel using (a₁; a₂)
open import SixClassification using (P)
open import LowProducts using (η)
open import NineKernel using (stable; right)
open import HopfCoordinates using (at-nine; first)
open import NineQuotient using (at-eleven; survived)
open import NineWhitehead using (marked; module W; module L)
open import Epsilon using (ε; distinct; nonzero)
import EighthClassification as Eight
import NineSpectrumEta as Eta
import StemSeven.EtaPre as Pre

private
  open IsGroupHom
  module A = GroupStr (snd (Stem.G 8 0))
  module B = GroupStr (snd (Stem.G 9 0))
  z = GroupStr.1g (snd P)
  e = fst Eight.stable

by-η : GroupHom (Stem.G 8 0) (Stem.G 9 0)
by-η = compGroupHom (GroupEquiv→GroupHom (Stem.stabilize 8 1)) (Pre.With.At.by (η 15) (S₊∙ 11))

abstract
  quaternion : (c : Candidate) → fst (fst (at-eleven c)) a₁ ≡ fst by-η Eight.ν̄
  quaternion c = survived c a₁ ∙ Quaternionic.q c

  complex : (c : Candidate) → fst (fst (at-eleven c)) a₂ ≡ fst by-η ε
  complex c = survived c a₂ ∙ Complex.b c

  different : ε ≡ Eight.ν̄ → Empty.⊥
  different p = T.rec Empty.isProp⊥ (λ c → fzero≠fone {k = 0}
    (cong fst (sym (retEq (fst (at-eleven c)) a₂) ∙ cong (invEq (fst (at-eleven c)))
      (complex c ∙ cong (fst by-η) p ∙ sym (quaternion c))
      ∙ retEq (fst (at-eleven c)) a₁))) exists

  -- Among the four classes only the sum remains.
  epsilon : ε ≡ Eight.ν̄ A.· Eight.ση
  epsilon = choose (invEq e ε) (sym (secEq e ε))
    where
    R : fst Eight.Klein → Type₀
    R v = ε ≡ fst e v → ε ≡ Eight.ν̄ A.· Eight.ση
    choose : (v : fst Eight.Klein) → R v
    choose (i , j) = ℤ/2-elim {A = λ b → (t : fst C₂) → R (b , t)}
      (ℤ/2-elim {A = λ t → R ((0 , tt) , t)}
        (λ p → Empty.rec (nonzero (p ∙ pres1 (snd Eight.stable))))
        (λ p → Empty.rec (distinct (p ∙ Eight.second))))
      (ℤ/2-elim {A = λ t → R ((1 , tt) , t)}
        (λ p → Empty.rec (different (p ∙ Eight.first)))
        (λ p → p ∙ pres· (snd Eight.stable) Eight.e₁ Eight.e₂ ∙ cong₂ A._·_ Eight.first Eight.second))
      i j

  compatible : (x : fst W.G) → fst stable (fst right x) ≡ fst by-η (fst W.E x)
  compatible = S.elim (λ _ → S.isSetPathImplicit) λ f →
    cong S.∣_∣₂ (cong (suspMap 18) (suspend-composite-at 16 17 f (η 14))
      ∙ suspend-composite-at 17 18 (suspMap 16 f) (η 15))

  octonion : (c : Candidate) →
    fst stable (fst (fst (at-nine c)) ((1 , tt) , z)) ≡ fst by-η Eight.ση
  octonion c = cong (fst stable) (first c ∙ marked) ∙ compatible L.ση ∙ cong (fst by-η) L.E-ση

  sum : (c : Candidate) → fst (fst (at-eleven c)) a₂ ≡
    fst (fst (at-eleven c)) a₁ B.· fst by-η Eight.ση
  sum c = complex c ∙ cong (fst by-η) epsilon ∙ pres· (snd by-η) Eight.ν̄ Eight.ση
    ∙ cong (B._· fst by-η Eight.ση) (sym (quaternion c))
