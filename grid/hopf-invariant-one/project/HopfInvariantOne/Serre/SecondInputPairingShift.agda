{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.SecondInputPairingShift where

-- All first-coordinate loops interchange with the input suspension
-- in the second coordinate. Their actual inversions are retained until
-- the final exponent-two target group removes the signs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.RawArrowSquareNaturality using (pointed-transport-refl)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-identity-point)
open import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality using (one-natural-point)
open import HopfInvariantOne.Serre.LESBoundaryInterchange using (inverse-loop)
open import HopfInvariantOne.Serre.ShiftedBoundaryCompatibility using (inversion-on-homotopy)
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Geometry.LoopMappingPairing as P
import HopfInvariantOne.Geometry.LoopMappingPairingNaturality as N
import HopfInvariantOne.Geometry.SmashFactorNaturality as F
import HopfInvariantOne.Geometry.LoopMappingTranspose as T
import HopfInvariantOne.Serre.LoopInputFlatten as Flat
import HopfInvariantOne.Serre.LoopPairingNaturality as One
import HopfInvariantOne.Serre.TwoVariableLoopExchange as Ex

private variable ℓ : Level

sign : (m : ℕ) (B : Pointed ℓ) → Ω B →∙ Ω B
sign zero B = idfun∙ (Ω B)
sign (suc m) B = inverse-loop B ∘∙ sign m B

sign-invisible : (n m : ℕ) (B : Pointed ℓ) (G : AbGroup ℓ)
  (h : AbGroupHom (πAb n (Ω B)) G) (self : (g : G .fst) → AbGroupStr.-_ (G .snd) g ≡ g)
  (x : πAb n (Ω B) .fst) → h .fst (πAbMap n (sign m B) .fst x) ≡ h .fst x
sign-invisible n zero B G h self x = cong (h .fst) (map-identity-point n (Ω B) x)
sign-invisible n (suc m) B G h self x = cong (h .fst) (map-compose n (inverse-loop B) (sign m B) x
    ∙ inversion-on-homotopy n B _)
  ∙ IsGroupHom.presinv (h .snd) _ ∙ self _ ∙ sign-invisible n m B G h self x

raise : (m n : ℕ) (D : Pointed ℓ) (x : πAb n ((Ω^ (suc m)) D) .fst)
  → Shift.iterated (suc m) n D .fst .fst x
    ≡ subst (λ k → πAb k D .fst) (+-suc m n)
       (Shift.iterated m (suc n) D .fst .fst (Shift.one n ((Ω^ m) D) .fst .fst x))
raise m n D x = sym (fromPathP (λ i → filler i .fst .fst x))
  where
  family = λ k → AbGroupEquiv (πAb n ((Ω^ (suc m)) D)) (πAb k D)
  filler = transport-filler (cong family (+-suc m n))
    (compGroupEquiv (Shift.one n ((Ω^ m) D)) (Shift.iterated m (suc n) D))

module Construction {A B D : Pointed ℓ} (q : A →∙ (B →∙ D ∙)) where
  pre : (m : ℕ) (Z : Pointed ℓ) → (Ω B →∙ Z ∙) →∙ (Ω B →∙ Z ∙)
  pre m = F.precompose-map (sign m B)
  single : (Z : Pointed ℓ) → (Ω B →∙ Z ∙) →∙ (Ω B →∙ Z ∙)
  single = F.precompose-map (inverse-loop B)
  normal : (m : ℕ)
    → post∘∙ (Ω B) (Flat.flat m D) ∘∙ N.iterate m (Ex.second q)
      ≡ pre m ((Ω^ (suc m)) D) ∘∙ Ex.second (N.iterate m q)
  normal zero = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
    (funExt λ a → →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p → cong (λ h → h .fst (Ω→ (q .fst a) .fst p)) (pointed-transport-refl (Ω D))))
  normal (suc m) = cong (λ h → post∘∙ (Ω B) h ∘∙ N.iterate (suc m) (Ex.second q)) (Flat.flat-suc m D)
    ∙ One.loop-curried-post (Flat.flat m D) (N.iterate m (Ex.second q))
    ∙ cong One.loop-curried (normal m)
    ∙ One.loop-curried-second (sign m B) (Ex.second (N.iterate m q))
    ∙ cong (pre m ((Ω^ (suc (suc m))) D) ∘∙_) (Ex.exchange (N.iterate m q))
    ∙ →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
        (funExt λ a → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p → refl))

  at-rep : (m : ℕ) (x : typ ((Ω^ m) A))
    → Flat.flat m D ∘∙ T.Curried.lifted (Ex.second q) m .fst x
      ≡ Ω→ (T.Curried.lifted q m .fst x) ∘∙ sign m B
  at-rep m x = cong (λ h → Flat.flat m D ∘∙ h .fst x) (N.agrees m (Ex.second q))
    ∙ cong (λ h → h .fst x) (normal m)
    ∙ cong (λ h → Ω→ (h .fst x) ∘∙ sign m B) (sym (N.agrees m q))

  signed-shift : (p n : ℕ) (x : πAb p A .fst) (y : πAb n (Ω B) .fst)
    → Shift.one ((2 + p) + n) D .fst .fst (P.Curried.pairing p n (Ex.second q) x y)
      ≡ subst (λ k → πAb k D .fst) (+-suc (2 + p) n)
         (P.Curried.pairing p (suc n) q x (Shift.one n B .fst .fst (πAbMap n (sign (2 + p) B) .fst y)))
  signed-shift p n = ST.elim (λ _ → isSetΠ λ _ → ST.isSetPathImplicit) (λ x y →
    Flat.flatten m n D (πAbMap n (h' x) .fst y)
    ∙ cong (Shift.iterated (suc m) n D .fst .fst)
      (sym (map-compose n (Flat.flat m D) (h' x) y)
        ∙ cong (λ v → πAbMap n v .fst y) (at-rep m x)
        ∙ map-compose n (Ω→ (h x)) (sign m B) y)
    ∙ raise m n D _
    ∙ cong (λ z → subst (λ k → πAb k D .fst) (+-suc m n) (Shift.iterated m (suc n) D .fst .fst z))
       (sym (one-natural-point n (h x) _)))
    where
    m = 2 + p
    h' = T.Curried.lifted (Ex.second q) m .fst
    h = T.Curried.lifted q m .fst

  unsigned-shift : (p n : ℕ) (x : πAb p A .fst) (y : πAb n (Ω B) .fst)
    (self : (z : πAb ((2 + p) + suc n) D .fst) → AbGroupStr.-_ (πAb ((2 + p) + suc n) D .snd) z ≡ z)
    → Shift.one ((2 + p) + n) D .fst .fst (P.Curried.pairing p n (Ex.second q) x y)
      ≡ subst (λ k → πAb k D .fst) (+-suc (2 + p) n)
         (P.Curried.pairing p (suc n) q x (Shift.one n B .fst .fst y))
  unsigned-shift p n x y self = signed-shift p n x y ∙ cong (subst (λ k → πAb k D .fst) (+-suc (2 + p) n))
    (sign-invisible n (2 + p) B _ (compGroupHom (GroupEquiv→GroupHom (Shift.one n B))
      (P.Curried.right-hom p (suc n) q x)) self y)
