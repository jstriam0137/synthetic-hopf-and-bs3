{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SignedProjectiveCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.Polar.JoinMaps as J
import TorusSmallRestriction as Torus
import SmallProjectiveDesuspension as Stage
import TorusEulerSquare as Euler
import LoopSphereCube as James
import ThreeCellLift as Lift
open import StemThree.CyclicCoordinateBound using (modulo)

module CP = Stage.CP
X = CP.HP 3
f = CP.classifier 3

private
  j₃ = compEquiv (J.map-equiv Stage.circle Stage.circle) (fst (joinSphereEquiv∙ 1 1))
  j₅ = compEquiv (J.map-equiv j₃ Stage.circle) (fst (joinSphereEquiv∙ 3 1))
  j₇ = compEquiv (J.map-equiv j₅ Stage.circle) (fst (joinSphereEquiv∙ 5 1))

  conn : isConnectedFun 8 f
  conn b = Tr.rec isPropIsContr (λ p → subst (λ u → isConnected 8 (fiber f u)) p
    (isConnectedRetractFromIso 8 (equivToIso (compEquiv (Fib.fiberEquiv (CP.coordinates 3) _) j₇))
      (sphereConnected 7))) (fst (isConnectedPath 1
        (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt Torus.BT) b))

  pull6 : GroupEquiv (coHomGr 6 (typ Torus.BT)) (coHomGr 6 X)
  fst pull6 = isoToEquiv (ST.setTruncIso (elim.isIsoPrecompose f 8
    (λ _ → coHomK 6 , Tr.isOfHLevelTrunc 8) conn))
  snd pull6 = snd (coHomMorph 6 f)

  R = ℤGroup/ 3
  module Z = GroupStr (snd R)
  measure : GroupHom (coHomGr 6 X) R
  measure = compGroupHom (GroupEquiv→GroupHom
    (compGroupEquiv (invGroupEquiv pull6) Euler.cube-coordinate)) (modulo 2)

  cube : {A : Type₀} → coHom 2 A → coHom 6 A
  cube u = u ⌣ (u ⌣ u)

  natural : (u : coHom 2 (typ Torus.BT)) → cube (coHomFun 2 f u) ≡ fst (fst pull6) (cube u)
  natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

c : coHom 2 X
c = coHomFun 2 f Euler.c

private
  unit : measure .fst (cube c) ≡ fst (modulo 2) (pos 1)
  unit = cong (fst measure) (natural Euler.c)
    ∙ cong (λ z → fst (modulo 2) (Euler.cube-coordinate .fst .fst z))
      (retEq (fst pull6) (cube Euler.c)) ∙ cong (fst (modulo 2)) Euler.cube-at-one

  d : fst R → fst R
  d z = z Z.· z
  reflect : (z : fst R) → d z ≡ Z.1g → z ≡ Z.1g
  reflect (0 , _) p = toℕ-injective {k = 3} refl
  reflect (1 , _) p = Cubical.Data.Empty.rec (snotz (cong fst p))
  reflect (2 , _) p = Cubical.Data.Empty.rec (snotz (cong fst p))

  ev = fst measure
  double : {n : ℕ} → coHom n X → coHom n X
  double a = a +ₕ a
  cube-double : (a : coHom 2 X) → ev (cube (double a)) ≡ d (d (d (ev (cube a))))
  cube-double a =
    cong ev (rightDistr-⌣ 2 4 a a _
      ∙ cong double (cong (a ⌣_) (rightDistr-⌣ 2 2 a a _
        ∙ cong double (leftDistr-⌣ 2 2 a a a))
        ∙ leftDistr-⌣ 2 4 a _ _ ∙ cong double (leftDistr-⌣ 2 4 a _ _)))
    ∙ IsGroupHom.pres· (snd measure) _ _
    ∙ cong d (IsGroupHom.pres· (snd measure) _ _ ∙ cong d (IsGroupHom.pres· (snd measure) _ _))

  triple : fst R → fst R
  triple z = z Z.· (z Z.· z)
  kills : (z : fst R) → d (triple z) ≡ Z.1g
  kills (0 , _) = toℕ-injective {k = 3} refl
  kills (1 , _) = toℕ-injective {k = 3} refl
  kills (2 , _) = toℕ-injective {k = 3} refl

  loop-zero : (h : X → typ (Ω (S₊∙ 3))) → ev (cube ST.∣ (λ x → James.bottom-class (h x)) ∣₂) ≡ Z.1g
  loop-zero h = cong ev (James.cup-cube-is-six h)
    ∙ IsGroupHom.pres· (snd measure) _ _ ∙ cong d
      (IsGroupHom.pres· (snd measure) a (a +ₕ a)
      ∙ cong (ev a Z.·_) (IsGroupHom.pres· (snd measure) a a)) ∙ kills (ev a)
    where
    a : coHom 6 X
    a = ST.∣ (λ x → James.third-divided-power (h x)) ∣₂

power-of-two : ℕ → coHom 2 X
power-of-two zero = c
power-of-two (suc k) = double (power-of-two k)

private
  survives : (k : ℕ) → ev (cube (power-of-two k)) ≡ Z.1g → ⊥
  survives zero p = snotz (cong fst (sym unit ∙ p))
  survives (suc k) p = survives k (reflect _ (reflect _ (reflect _ (sym (cube-double (power-of-two k)) ∙ p))))

-- A genuine CP³, the universal circle Euler class and the actual ΩS³.
no-loop-lift : (k : ℕ) (h : X → typ (Ω (S₊∙ 3))) →
  ST.∣ (λ x → James.bottom-class (h x)) ∣₂ ≡ power-of-two k → ⊥
no-loop-lift k h p = survives k (cong (λ u → ev (cube u)) (sym p) ∙ loop-zero h)

private
  survive-negative : (a : coHom 2 X) → ev (cube (-ₕ a)) ≡ Z.1g → ev (cube a) ≡ Z.1g
  survive-negative a p = sym (GroupTheory.invInv R (ev (cube a)))
    ∙ cong Z.inv (sym sign ∙ p) ∙ GroupTheory.inv1g R
    where
    sign : ev (cube (-ₕ a)) ≡ Z.inv (ev (cube a))
    sign = cong ev (cong ((-ₕ a) ⌣_) (-ₕDistₗᵣ 2 2 a a) ∙ sym (-ₕDistₗ 2 4 a (a ⌣ a)))
      ∙ IsGroupHom.presinv (snd measure) (cube a)

  conn₁ : isConnectedFun 4 (CP.classifier 1)
  conn₁ b = Tr.rec isPropIsContr (λ p → subst (λ u → isConnected 4 (fiber (CP.classifier 1) u)) p
    (isConnectedRetractFromIso 4 (equivToIso (compEquiv (Fib.fiberEquiv (CP.coordinates 1) _) j₃))
      (sphereConnected 3))) (fst (isConnectedPath 1
        (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt Torus.BT) b))

  pull₂ : Iso (coHom 2 (typ Torus.BT)) (coHom 2 X)
  pull₂ = ST.setTruncIso (elim.isIsoPrecompose f 4 (λ _ → coHomK 2 , Tr.isOfHLevelTrunc 4)
    (isConnectedFunSubtr 4 4 f conn))
  pull₁ : Iso (coHom 2 (typ Torus.BT)) (coHom 2 (CP.HP 1))
  pull₁ = ST.setTruncIso (elim.isIsoPrecompose (CP.classifier 1) 4
    (λ _ → coHomK 2 , Tr.isOfHLevelTrunc 4) conn₁)

line : CP.HP 1 → X
line z = CP.inclusion 2 (CP.inclusion 1 z)

private
  restrict : coHom 2 X → coHom 2 (CP.HP 1)
  restrict = coHomFun 2 line
  commutes : (v : coHom 2 (typ Torus.BT)) → restrict (Iso.fun pull₂ v) ≡ Iso.fun pull₁ v
  commutes = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  reflect-line : (a b : coHom 2 X) → restrict a ≡ restrict b → a ≡ b
  reflect-line a b p = sym (Iso.sec pull₂ a) ∙ cong (Iso.fun pull₂)
    (isoFunInjective pull₁ (Iso.inv pull₂ a) (Iso.inv pull₂ b)
    (sym (commutes (Iso.inv pull₂ a)) ∙ cong restrict (Iso.sec pull₂ a) ∙ p
      ∙ cong restrict (sym (Iso.sec pull₂ b)) ∙ commutes (Iso.inv pull₂ b))) ∙ Iso.sec pull₂ b

  module D = Lift.DoubleUnit
  section-over : {A B : Type₀} (f : A → B) → isConnectedFun 4 f →
    (b : A → coHomK 2) → Σ[ s ∈ (B → coHomK 2) ] ((a : A) → b a ≡ s (f a))
  section-over f conn b = Iso.inv precomp b , λ a i → Iso.sec precomp b (~ i) a
    where
    precomp = elim.isIsoPrecompose f 4 (λ _ → coHomK 2 , Tr.isOfHLevelTrunc 4) conn

  abstract
    stable-section : Σ[ s ∈ (typ (Ω (Ω (Ω (S₊∙ 5)))) → coHomK 2) ]
      ((a : typ (Ω (S₊∙ 3))) → James.bottom-class a ≡ s (D.g .fst a))
    stable-section = section-over (fst D.g) (isConnectedFunSubtr 4 1 (fst D.g) D.connected) James.bottom-class

stable-class : typ (Ω (Ω (Ω (S₊∙ 5)))) → coHomK 2
stable-class = fst stable-section

stable-reads : (a : typ (Ω (S₊∙ 3))) → James.bottom-class a ≡ stable-class (D.g .fst a)
stable-reads = snd stable-section

-- A degree measurement on CP¹ suffices. The obstruction uses the cube
-- on CP³; the desuspension keeps the entire CP² restriction.
no-stable-map : (k : ℕ) (g : X → typ (Ω (Ω (Ω (S₊∙ 5))))) →
  let l = ST.∣ (λ z → stable-class (g (line z))) ∣₂
      u = power-of-two k
  in (l ≡ restrict u) ⊎ (l ≡ restrict (-ₕ u)) → ⊥
no-stable-map k g sign = PT.rec Cubical.Data.Empty.isProp⊥ (λ lift → obstruct lift sign) (Stage.desuspend g)
  where
  u = power-of-two k
  obstruct : (Σ[ h ∈ (X → typ (Ω (S₊∙ 3))) ]
    ((z : CP.HP 2) → D.g .fst (h (CP.inclusion 2 z)) ≡ g (CP.inclusion 2 z))) →
    let l = ST.∣ (λ z → stable-class (g (line z))) ∣₂
    in (l ≡ restrict u) ⊎ (l ≡ restrict (-ₕ u)) → ⊥
  obstruct (h , same) (inl plus) = no-loop-lift k h
    (reflect-line ST.∣ (λ x → James.bottom-class (h x)) ∣₂ u (q ∙ plus))
    where
    q : restrict ST.∣ (λ x → James.bottom-class (h x)) ∣₂ ≡ ST.∣ (λ z → stable-class (g (line z))) ∣₂
    q = cong ST.∣_∣₂ (funExt λ z → stable-reads (h (line z))
      ∙ cong stable-class (same (CP.inclusion 1 z)))
  obstruct (h , same) (inr minus) = survives k (survive-negative u
    (cong (λ v → ev (cube v)) (sym (reflect-line ST.∣ (λ x → James.bottom-class (h x)) ∣₂ (-ₕ u) (q ∙ minus)))
      ∙ loop-zero h))
    where
    q : restrict ST.∣ (λ x → James.bottom-class (h x)) ∣₂ ≡ ST.∣ (λ z → stable-class (g (line z))) ∣₂
    q = cong ST.∣_∣₂ (funExt λ z → stable-reads (h (line z))
      ∙ cong stable-class (same (CP.inclusion 1 z)))
