{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FirstOccurrenceMarked where

-- Normalize the first odd-primary class of S³ by the Bockstein of
-- the integral divided power on the circle bundle. This fixes a
-- generator without choosing the signs of any attaching maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import CircleReadback
import CircleUnitFiltration
import MooreBottomRange

private module FirstOccurrenceBase where
  -- The first p-primary homotopy group of S³, for p = 3 + q.
  -- At the final pair the incidence p gives exactly Cₚ. The same
  -- comparison in the preceding degrees gives the vanishing line.
  open import Cubical.Foundations.Equiv using (idEquiv)
  open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; ·-identityʳ)
  open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; suc-≤-suc; pred-≤-pred; zero-<suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse)
  open import StemSeven.CircleExponents using (four)
  open import LoopDetection using (Killed)
  open import PrimeBridge using (Part; module Over)
  open import PrimeTransfer using (Reduced; module Powers)
  open import PrimaryVanishing using (Free)

  module At (q : ℕ) (u : (k : ℕ) → k < suc q → Inverse (3 + q) (2 + k)) where
    p = 3 + q
    private
      n = q · 2
      H = λ (t : ℕ) → π'Gr (4 + t) (S₊∙ 3)
      c = λ (t : ℕ) → π'-comm (3 + t) {A = S₊∙ 3}
      module M = MooreBottomRange.At n (suc q)
      Y = M.A.Y
      module F = CircleUnitFiltration.At p

      skeleton : T.∥ F.Model q ∥₁
      skeleton = F.model q (λ k h → u k (suc-≤-suc h))

      two : Inverse p 2
      two = u 0 zero-<suc

      Answer = λ (j : ℕ) → Part p (H j) (c j) (π'Gr (3 + j) Y)

      abstract
        height : (j : ℕ) → j ≤ suc n → 4 + j + 2 ≤ 7 + n
        height j (l , e) = l , solveℕ! ∙ cong (6 +_) e

        compare : (j : ℕ) → j ≤ suc n →
          (m : ℕ) → Inverse p m → Killed (p · m) (π'Gr (4 + j) Y) →
          Killed p (π'Gr (3 + j) Y) → T.∥ Answer j ∥₁
        compare j range m inv high low = T.rec {A = F.Model q} {P = T.∥ Answer j ∥₁} T.squash₁ (λ { (X , i , conn , cx , f , test) →
          Over.result j p {A = Y} {X = X} {B = X} M.support cx (isConnectedSubtr 3 1 cx)
            f test (idfun∙ X) isConnectedId (λ _ _ _ → snd (idEquiv _))
            m inv high low {G = H j} (c j) (CircleReadback.On.equivalence j X i
              (isConnectedFun≤ (4 + j + 2) (7 + n) i (height j range) conn)) })
          skeleton

        bottom : T.∥ Answer (suc n) ∥₁
        bottom = compare (suc n) ≤-refl 2 two M.high M.period

        low : (j : ℕ) → j ≤ n → Free p (H j)
        low j h x a = T.rec {A = Answer j} (S.squash₂ _ _) (λ t →
          cong fst (isContr→isProp (isOfHLevelRespectEquiv 0 (fst (snd t)) (M.below j h))
            (x , a) (1π' (5 + j) {A = S₊∙ 3} , rUnitℤ· (H j) (pos p))))
          (compare j (Cubical.Data.Nat.Order.≤-suc h) 1 (inverse p 1 1 0 refl)
            (subst (λ d → Killed d (π'Gr (4 + j) Y)) (sym (·-identityʳ p)) (M.lower-period j h))
            (λ _ → isContr→isProp (M.below j h) _ _))

    G = π'Gr (5 + q · 2) (S₊∙ 3)
    comm = π'-comm (4 + q · 2) {A = S₊∙ 3}
    module Primary = Torsion G comm p

    abstract
      reduced : Reduced p G
      reduced x e = T.rec {A = Answer (suc n)} (S.squash₂ _ _) (λ t → fst t x e) bottom

      chart : T.∥ GroupEquiv (ℤGroup/ p) Primary.group ∥₁
      chart = T.map {A = Answer (suc n)} (λ t → compGroupEquiv M.chart (snd t)) bottom

      below : (t : ℕ) → t < 2 + q · 2 → Free p (π'Gr (3 + t) (S₊∙ 3))
      below zero _ x e = sym (snd two (π'Gr 3 (S₊∙ 3)) x e)
        ∙ cong (pos (fst two) ℤ[ π'Gr 3 (S₊∙ 3) ]·_) (four x) ∙ rUnitℤ· (π'Gr 3 (S₊∙ 3)) (pos (fst two))
      below (suc j) e = low j (pred-≤-pred (pred-≤-pred e))

    open Powers p G reduced public using (reduce)

open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; snotz)
open import Cubical.Data.Nat.Order using (_<_; suc-≤-suc)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as Tr
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₕ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; line)
open import StemSeven.ProjectiveApproximation using (on-unit)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.TorsionTransfer using (Inverse)
open import MultipleLift using (module By)
open import PrimeTransfer using (module Along)
import CircleDividedPowers

import PrimeBocksteinCriterion

private
  pole = toSusp (S₊∙ 2) (ptSn 2)
  over : b pole ≡ pt BT
  over = on-unit (ptSn 2) ∙ cong (CP.classifier 1) (retEq line (pt (CP.HP∙ 1)))
  X : Pointed₀
  X = R , pole , sym over

  abstract
    basepoint : (n : ℕ) {Z : Pointed₀} {Y : Pointed₀} (i : typ Z → typ Y) →
      isConnectedFun (7 + n) i → isConnected 4 (typ Z) → Tr.∥ i (pt Z) ≡ pt Y ∥ 1
    basepoint n {Z} {Y} i c cz = fst (isConnectedPath 1 cr (i (pt Z)) (pt Y))
      where
      cr : isConnected 2 (typ Y)
      cr = isConnectedFun→isConnected 2 (isConnectedFunCancel i (λ _ → tt) 1
        (isConnectedFun≤ 1 (7 + n) i Cubical.Data.Nat.Order.zero-<suc c)
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 2 cz)))

module At (q : ℕ) (u : (k : ℕ) → k < suc q → Inverse (3 + q) (2 + k)) where
  module Base = FirstOccurrenceBase.At q u
  open Base public using (p; G; comm; module Primary; below; reduced; reduce)
  C = ℤGroup/ p
  private
    n = q · 2
    P = CircleDividedPowers.chart (suc q)
    e = fst P
    abstract
      nonzero : ¬ fst (fst e) fone ≡ 0ₕ (6 + n)
      nonzero h = snotz (cong fst (sym (retEq (fst e) fone)
        ∙ cong (invEq (fst e)) (h ∙ sym (IsGroupHom.pres1 (snd e)))
        ∙ retEq (fst e) (0 , tt)))

  integral : coHom (6 + q · 2) R
  integral = fst (fst e) fone

  private module Test = PrimeBocksteinCriterion.At (suc n) q u X integral (snd P integral) nonzero
  private
    module A = Test.A
    module F = CircleUnitFiltration.At p
    module M = MooreBottomRange.At n (suc q)
    read = invGroupEquiv (CircleReadback.On.equivalence (suc n) X (idfun R) isConnectedId)
    module V = Along p {A = G} {B = A.G} comm A.comm
      (GroupEquiv→GroupHom read) (By.equivalence p read) reduced

    abstract
      source : T.∥ GroupEquiv C A.Primary.group ∥₁
      source = T.map {A = GroupEquiv C Primary.group} (λ x → compGroupEquiv x V.equivalence) Base.chart

      terminal : (Z : Pointed₀) → F.Maps q (typ Z) → Test.Pair Z
      terminal Z h = M.A.g , M.support , M.period , h

      model : F.Model q → T.∥ Test.Cover ∥₁
      model (Z , i , c , cz , h) = Tr.rec {A = i (pt Z) ≡ pt X} {n = 1} {B = T.∥ Test.Cover ∥₁}
        T.squash₁ (λ a → T.∣ Z , (i , a) , isConnectedFunSubtr (6 + n) 1 i c , cz , terminal Z h ∣₁)
        (basepoint n {Z = Z} {Y = X} i c cz)

      cover : T.∥ Test.Cover ∥₁
      cover = T.rec {A = F.Model q} T.squash₁ model (F.model q (λ k h → u k (suc-≤-suc h)))

    module D = Test.Given source cover

  abstract
    chart : GroupEquiv C Primary.group
    chart = compGroupEquiv D.chart (invGroupEquiv V.equivalence)

  generator : fst G
  generator = fst (fst (fst chart) fone)

  abstract
    normalized : (w : A.Choice) →
      fst (A.read w) (fst (fst V.equivalence) (fst (fst chart) fone)) ≡ fst (fst A.C.chart) fone
    normalized w = cong (fst (A.read w)) (secEq (fst V.equivalence) _) ∙ D.normalized w
