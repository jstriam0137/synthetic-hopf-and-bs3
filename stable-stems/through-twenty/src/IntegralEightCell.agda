{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralEightCell where

-- The fibre of the bottom cell of K(ℤ,8) has one possible
-- obstruction in degree nine. Its generator has order two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; invEq)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.ZCohomology.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; GroupEquiv; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import TripleCriterion using (higher)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import CellObstruction using (pointed)
open IsGroupHom using (pres1)

K = coHomK-ptd 8
X = typ K
o = pt K
s : S₊ 8 → X
s a = Tr.∣ a ∣ₕ
module L = π'LES {A = S₊∙ 8} {B = K} (s , refl)
F = L.fib
private
  G = π'Gr 8 F
  H = π'Gr 8 (S₊∙ 8)
  i = L.fib→A 8

abstract
  conn : isConnectedFun 10 s
  conn = elim.isConnectedPrecompose s 10 (λ P → (λ t → Tr.elim (λ z → P z .snd) t) , λ _ → refl)

private
  abstract
    nine : (x : π' 9 K) → x ≡ 1π' 9
    nine = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
      (isConnected→∙ {A = S₊∙ 9} {B = K} 10 0 (sphereConnected 9) (Tr.isOfHLevelTrunc 10) u _)

    ten : (x : π' 10 K) → x ≡ 1π' 10
    ten = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
      (isConnected→∙ {A = S₊∙ 10} {B = K} 10 0
        (isConnectedSubtr 10 1 (sphereConnected 10)) (Tr.isOfHLevelTrunc 10) u _)

    inject : isInjective i
    inject x p = T.rec (S.squash₂ _ _) (λ { (y , q) → sym q ∙ cong (fst (L.B→fib 8)) (ten y)
      ∙ pres1 (snd (L.B→fib 8)) }) (L.Ker-fib→A⊂Im-B→fib 8 x p)

    onto : isSurjective i
    onto x = L.Ker-A→B⊂Im-fib→A 8 x (nine _)

    below : (x : π' 8 (S₊∙ 9)) → x ≡ 1π' 8
    below = S.elim (λ _ → S.isSetPathImplicit) λ u → pointed u
      (T.map (λ q → pt (S₊∙ 9) , funExt q) (sphere 8 (λ x → fst u x ≡ pt (S₊∙ 9))
        (λ x → isConnectedPath 9 (sphereConnected 9) _ _)))

  module Cover (g : S₊∙ 9 →∙ F) (sur : isSurjective (π'∘∙Hom 8 g)) where
    module A = π'LES g
    abstract
      low : isContr (π' 8 A.fib)
      low = 1π' 8 , λ x → T.rec (S.squash₂ _ _) (λ { (y , p) →
        sym (A.Im-A→B⊂Ker-B→fib 7 y (sur y)) ∙ p })
        (A.Ker-fib→A⊂Im-B→fib 7 x (below _))

      covers : isConnectedFun 10 (fst g)
      covers y = Tr.rec isPropIsContr (λ p → subst (λ z → isConnected 10 (fiber (fst g) z)) p
        (higher A.fib 7 (isConnectedFunCancel' (fst g) (λ _ → tt) 9
          (isConnected→isConnectedFun 10 (conn o)) (isConnected→isConnectedFun 9
            (isConnectedSubtr 9 1 (sphereConnected 9))) (pt F)) low))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 8 (conn o)) (pt F) y))

Coordinate = GroupEquiv (ℤGroup/ 2) H

module On (e : Coordinate) where
  private module C = Chart 1 H e
  abstract
    order : (x : fst G) → pos 2 ℤ[ G ]· x ≡ 1π' 9
    order x = inject _ (homPresℤ· i x (pos 2) ∙ C.period _)

  private
    abstract
      spans : (g : S₊∙ 9 →∙ F) → fst i S.∣ g ∣₂ ≡ C.generator → isSurjective (π'∘∙Hom 8 g)
      spans g u x =
        let n = pos (fst (invEq (fst e) (fst i x)))
            f = π'∘∙Hom 8 g
            a = S.∣ idfun∙ (S₊∙ 9) ∣₂
        in T.∣ n ℤ[ π'Gr 8 (S₊∙ 9) ]· a ,
           homPresℤ· f a n ∙ cong (n ℤ[ G ]·_) (cong S.∣_∣₂ (∘∙-idˡ g))
           ∙ isInjective→isMono i inject (homPresℤ· i S.∣ g ∣₂ n ∙ cong (n ℤ[ H ]·_) u ∙ C.generates _) ∣₁

      at : (x : fst G) → fst i x ≡ C.generator →
        T.∥ Σ[ g ∈ (S₊∙ 9 →∙ F) ] isConnectedFun 10 (fst g) ∥₁
      at = S.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁)))
        (λ g q → T.∣ g , Cover.covers g (spans g q) ∣₁)

  abstract
    cell : T.∥ Σ[ g ∈ (S₊∙ 9 →∙ F) ] isConnectedFun 10 (fst g) ∥₁
    cell = T.rec T.squash₁ (λ { (x , p) → at x p }) (onto C.generator)
