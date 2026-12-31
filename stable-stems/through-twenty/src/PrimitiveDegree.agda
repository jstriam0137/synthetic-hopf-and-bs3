{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimitiveDegree where

-- A self-map of a sphere whose degree is indivisible by three
-- induces a comparison at 3 in every homotopy degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; ·-distribˡ; ·-distribʳ; +-comm; +-suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Unit
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import StemSeven.TorsionTransfer using (Comm; inverse; Inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MultipleLift using (Divides)
open import PrimeCofibreTransfer using (Comparison)
import MooreUnitCoefficients as Coeff
open IsGroupHom

Primitive : (G : Group₀) → fst G → Type₀
Primitive G x = (z : fst G) → ¬ (x ≡ pos 3 ℤ[ G ]· z)

private
  Div : ℕ → Type₀
  Div k = Σ[ n ∈ ℕ ] k ≡ n · 3
  Unit : ℕ → Type₀
  Unit k = Σ[ i ∈ ℕ ] Σ[ j ∈ ℕ ] i · k ≡ suc (j · 3)

  abstract
    decide : (k : ℕ) → Div k ⊎ Unit k
    decide 0 = inl (0 , refl)
    decide 1 = inr (1 , 0 , refl)
    decide 2 = inr (2 , 1 , refl)
    decide (suc (suc (suc k))) with decide k
    ... | inl (j , e) = inl (suc j , cong (3 +_) e)
    ... | inr (i , j , e) = inr (i , i + j , sym (·-distribˡ i 3 k)
      ∙ cong (i · 3 +_) e ∙ +-suc (i · 3) (j · 3) ∙ cong suc (·-distribʳ i j 3))

  module Signed (G : Group₀) (c : Comm G) (x : fst G) where
    private module A = GroupStr (snd G)
    abstract
      positive : (k : ℕ) → Div k → Σ[ z ∈ fst G ] pos k ℤ[ G ]· x ≡ pos 3 ℤ[ G ]· z
      positive k (n , e) = pos n ℤ[ G ]· x ,
        cong (λ j → pos j ℤ[ G ]· x) (e ∙ ·-comm n 3) ∙ multiply G x 3 n

      divides : (i : ℤ) → Div (abs i) → Σ[ z ∈ fst G ] i ℤ[ G ]· x ≡ pos 3 ℤ[ G ]· z
      divides (pos k) d = positive k d
      divides (negsuc k) d = let z , t = positive (suc k) d in
        A.inv z , ℤ·-negsuc G k x ∙ cong A.inv t ∙ sym (presinv (snd (Torsion.scale G c 3)) z)

    unit : (i : ℤ) → Primitive G (i ℤ[ G ]· x) → Inverse 3 (abs i)
    unit i p with decide (abs i)
    ... | inl d = let z , t = divides i d in Empty.rec (p z t)
    ... | inr (a , b , t) = inverse 3 (abs i) a b t

module Along {D A B : Group₀} (f : GroupHom D A) (q : GroupHom D B)
    (u : Divides 3 q) where
  abstract
    project : (x : fst D) → Primitive A (fst f x) → Primitive B (fst q x)
    project x p y e = T.rec Empty.isProp⊥ (λ { (v , t , _) →
      p (fst f v) (cong (fst f) (sym t) ∙ homPresℤ· f v (pos 3)) }) (u x y (sym e))

module Sphere (n : ℕ) (g : S₊∙ (5 + n) →∙ S₊∙ (5 + n)) where
  private
    X = S₊∙ (5 + n)
    G = π'Gr (4 + n) X
    connected : isConnected 6 (typ X)
    connected = isConnectedSubtr 6 n (subst (λ j → isConnected j (typ X)) (+-comm 6 n) (sphereConnected (5 + n)))
    t = πₙ'Sⁿ-gen-by-idfun (4 + n) S.∣ g ∣₂
    i = fst t

  abstract
    unit : Primitive G S.∣ g ∣₂ → Inverse 3 (abs i)
    unit p = Signed.unit G (π'-comm (3 + n) {A = X}) S.∣ idfun∙ X ∣₂ i
      (subst (Primitive G) (snd t) p)

    compare : Primitive G S.∣ g ∣₂ → Comparison 3 (fst g)
    compare p A a k = Coeff.At.equivalence (3 + n) 3 (abs i) (unit p) g (i , refl , snd t) A a k

    divide : (r : ℕ) → Primitive G S.∣ g ∣₂ → Divides 3 (π'∘∙Hom (3 + r) g)
    divide r p = PrimeCofibreTransfer.On.divide 3 r g
      (isConnectedSubtr 3 3 connected)
      (isConnectedFunCancel' (fst g) (λ _ → Cubical.Data.Unit.tt) 4
        (isConnected→isConnectedFun _ (isConnectedSubtr 5 1 connected))
        (isConnected→isConnectedFun _ (isConnectedSubtr 4 2 connected)) (pt X))
      (compare p)
