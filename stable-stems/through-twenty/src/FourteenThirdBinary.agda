{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdBinary where

-- The James invariant splits off ε₃ν₁₁². A binary multiple
-- of a lift into the James fibre can be corrected within the
-- boundary image, using its exponent six.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import ThirdJamesMark using (module L)
open import ThreeByThree using (send; Period)
open import ReflectingJamesReadout using (james; comparison)
open import TwoValueRetraction using (C₂)
open import ThirteenComplete using (C₃)
open import FourteenEpsilonAxis using (x; y; G; A; pre; nonzero) renaming (james to reads)
open import ThirteenBottomComplete using (eighteen-five)
open import FibreCohomology using (down)
import FourteenFirstSuspension as First
import FourteenThreeDescent as Descent
import LowClassification as Low
import FourteenJamesLine as Line
import JamesTest
import JamesConnectivity
import JamesNinthColumn
import EtaAdjointBoundary
import LoopCancellation
import BinaryObstruction
import SplitTorsionFactor as Split
open IsGroupHom

H = L.H james 15
private
  B = π'Gr 17 (S₊∙ 5)
  abstract
    six : (v : fst B) → Period 6 B v
    six v = cong (pos 6 ℤ[ B ]·_) (sym (secEq (fst eighteen-five) v))
      ∙ send {n = 6} (GroupEquiv→GroupHom eighteen-five) u
        (≡-× (≡-× (six₃ (fst (fst u))) (six₂ (snd (fst u)))) (six₂ (snd u)))
      where
      u : fst (DirProd (DirProd C₃ C₂) C₂)
      u = invEq (fst eighteen-five) v
      six₂ : (c : fst C₂) → Period 6 C₂ c
      six₂ = ℤ/2-elim {A = Period 6 C₂} refl refl
      six₃ : (c : fst C₃) → Period 6 C₃ c
      six₃ (0 , _) = refl
      six₃ (1 , _) = refl
      six₃ (2 , _) = refl
      six₃ (suc (suc (suc n)) , ())

module At (p : JamesTest.Agreement james) where
  module J = JamesNinthColumn.On james p
  module F = J.F
  module D = J.G
  private
    module U = L.Source 15 using (adj; down; up)
    module V = L.Target 15 using (adj; up)
    module Boundary = EtaAdjointBoundary.On {X = S₊∙ 5} james using (exact; δ)
    module C = LoopCancellation.For D.fib (JamesConnectivity.On.connected-four james p) 13
      (λ a t → down a 16 (J.acyclic a t)) using (cancel)
    W = π'Gr 15 F.fib
    i = D.A→B 15
    d = D.B→fib 14
    r = F.fib→A 15
    f = compGroupHom r U.up

    abstract
      triangle : (a : π' 16 (S₊∙ 2)) → isInKer f (fst i a)
      triangle a = sym (compare a) ∙ First.zero a
        where
        compare : (u : π' 16 (S₊∙ 2)) → fst First.E u ≡ fst f (fst i u)
        compare = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 2} 15 u)
          ∙ cong (fst U.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kernel : (v : fst W) → isInKer f v → Period 6 W v
      kernel v q = T.rec (S.squash₂ _ _) (λ { (z , e) →
        cong (pos 6 ℤ[ W ]·_) (sym e) ∙ send {n = 6} (Boundary.δ 15) z (six z) })
        (Boundary.exact 15 v (isoFunInjective (fst U.adj) _ _ (q ∙ sym (pres1 (snd U.up)))))

    module Ob = BinaryObstruction.Along i d f (D.Ker-B→fib⊂Im-A→B 14)
      (D.Im-A→B⊂Ker-B→fib 14) C.cancel 1 1 kernel using (module At)

    abstract
      no-two : (v : fst W) → Period 2 G (fst f v) → isInKer f v
      no-two v t = T.rec (S.squash₂ _ _) (λ { (a , e) → sym e ∙ triangle a })
        (Ob.At.corrected 1 (inverse 3 2 2 1 refl) v (1π' 16) (triangle _ ∙ sym t))

  abstract
    cancel : (z : fst G) → isInKer H z → Period 2 G z → z ≡ 1π' 17
    cancel z h t = T.rec (S.squash₂ _ _) (λ { (v , e) →
      let eq = cong (fst U.up) e ∙ Iso.sec (fst U.adj) z
      in sym eq ∙ no-two v (cong (pos 2 ℤ[ G ]·_) eq ∙ t) })
      (F.Ker-A→B⊂Im-fib→A 15 (fst U.down z)
        (isoFunInjective (fst V.adj) _ _ (h ∙ sym (pres1 (snd V.up)))))

abstract
  value : fst H x ≡ y
  value = T.rec (S.squash₂ _ _) (reads james) comparison

  twice : Period 2 G x
  twice = send {n = 2} pre Low.generator (Chart.period 1 _ Low.eleven-three Low.generator)

  family : (h : JamesTest.James) → (p : JamesTest.Agreement h) → (v : fst G) →
    T.∥ (fst (L.H h 15) v ≡ 1π' 17) ⊎ (fst (L.H h 15) v ≡ y) ∥₁
  family h p = Line.At.cases h p

  cases : (v : fst G) → T.∥ (fst H v ≡ 1π' 17) ⊎ (fst H v ≡ y) ∥₁
  cases v = T.rec {A = JamesTest.Agreement james} T.squash₁ (λ p → family james p v) comparison

  cancel : (v : fst G) → isInKer H v → Period 2 G v → v ≡ 1π' 17
  cancel v t s = T.rec (S.squash₂ _ _) (λ p → At.cancel p v t s) comparison

  halves : (v : fst G) → isInKer H v → T.∥ Σ[ u ∈ fst G ] pos 2 ℤ[ G ]· u ≡ v ∥₁
  halves v t = T.rec {A = JamesTest.Agreement james} T.squash₁ (λ p → Descent.At.kernel james p v t) comparison

module Chart₃ = Split.Bit {G = G} {A = A} (π'-comm 15 {A = S₊∙ 3}) H x y value nonzero twice cases cancel halves
  using (module Axis; K; auto; evaluation; inclusion; marked; read; section; split; torsion)
open Chart₃ public using (K; split; inclusion; auto; torsion; read; section; evaluation; marked; module Axis)

-- Hopf splittings transport the same remaining group to S⁴ and S².
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import UnstableClient using (quaternionic)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import ThirteenLow using (module Hopf)

eighteen-four : GroupEquiv ((C₂ ⊕ C 504) ⊕ (C₂ ⊕ K)) (π'Gr 17 (S₊∙ 4))
eighteen-four = compGroupEquiv (GroupEquivDirProd (All.eighteen-seven complete) split) (quaternionic 16)

seventeen-two : GroupEquiv (C₂ ⊕ K) (π'Gr 16 (S₊∙ 2))
seventeen-two = compGroupEquiv split (Hopf.chart 14)
