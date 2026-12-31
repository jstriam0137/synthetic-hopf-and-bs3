{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicBottom where

-- The boundary above S⁷ hits three times the bottom sphere of F.
-- Every such boundary representative is primitive at 3. A multiple
-- of three would give an order-three lift into F in bottom degree.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import ThreeByThree using (send; Period)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge)
open import ThirdCubicDescent using (W; R)
open import PrimitiveDegree using (Primitive)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import DoubleSuspensionBoundary as Double
import ThirdPrimitive
import TorsionLifts as L
open IsGroupHom

private
  module Free (n : ℕ) where
    H = π'Gr n (S₊∙ (suc n))
    integer : GroupHom H ℤGroup
    integer = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)
    abstract
      cancel : (x : fst H) → Period 3 H x → x ≡ 1π' (suc n)
      cancel x e = isoFunInjective (fst (πₙ'Sⁿ≅ℤ n)) x (1π' (suc n))
        (·lCancel (pos 3) (fst integer x) (fst integer (1π' (suc n)))
          (ℤ·≡· (pos 3) (fst integer x) ∙ sym (homPresℤ· integer x (pos 3))
            ∙ cong (fst integer) (e ∙ sym (rUnitℤ· H (pos 3)))
            ∙ homPresℤ· integer (1π' (suc n)) (pos 3)
            ∙ sym (ℤ·≡· (pos 3) (fst integer (1π' (suc n))))) (λ q → snotz (cong abs q)))

H = π'Gr 17 (S₊∙ 7)
U = π'Gr 6 (S₊∙ 7)
d = degree 4 3
post = π'∘∙Hom 15 d

module At (h : James) (s : Bridge h) (u : S₊∙ 5 →∙ Bridge.X s) where
  open Bridge s
  module B = Double.On {X = S₊∙ 7} h
  J = π'Gr 4 F.fib
  g = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
  α = fst g S.∣ u ∣₂
  v = k ∘∙ u
  module Mark (t : Period 3 R α) (p : Primitive R α) where
    private
      module O = ThirdPrimitive.Obstruction (B.δ 4) (F.fib→A 4)
        (π'-comm 3 {A = F.fib}) (B.zero 4)
      q₀ = π'∘∙Hom 4 q
      k₀ = π'∘∙Hom 4 k
      abstract
        exclude : (x : fst J) → Period 3 J x → ¬ (fst (F.fib→A 4) x ≡ α)
        exclude x a e = T.rec Empty.isProp⊥ (λ { (z , r , b) →
          T.rec Empty.isProp⊥ (λ { (y , c) → p (fst g y)
            (sym e ∙ cong (fst (F.fib→A 4)) (sym b)
              ∙ cong (fst g) (sym c) ∙ homPresℤ· g y (pos 3)) })
            (L.kernel q₀ 3 (to-sphere 1) z (Free.cancel 4 (fst q₀ z) (send {n = 3} q₀ z r))) })
          (L.lift k₀ 3 (to-fibre 1 11 refl) x a)

        exists : T.∥ Σ[ b ∈ fst U ] Primitive U b × (pos 3 ℤ[ J ]· S.∣ v ∣₂ ≡ fst (B.δ 4) b) ∥₁
        exists = T.map (λ { (b , e) → b , O.indivisible b S.∣ v ∣₂ (sym e) exclude , sym e })
          (B.exact 4 (pos 3 ℤ[ J ]· S.∣ v ∣₂) (homPresℤ· (F.fib→A 4) S.∣ v ∣₂ (pos 3) ∙ t))

    module Along (n : ℕ) (w : S₊∙ (suc n) →∙ S₊∙ 5) where
      Z = π'Gr (suc (suc n)) (S₊∙ 7)
      y : fst Z
      y = S.∣ suspMap (suc n) (suspMap n w) ∣₂
      f = compGroupHom (Double.With.pre w (S₊∙ 7)) (B.δ n)
      e = S.∣ idfun∙ (S₊∙ 7) ∣₂
      abstract
        unit : fst f e ≡ fst (B.δ n) y
        unit = cong (fst (B.δ n)) (cong S.∣_∣₂ (∘∙-idˡ (suspMap (suc n) (suspMap n w))))

        vanish : Period 3 Z y → isInKer (π'∘∙Hom n d) S.∣ w ∣₂ → isInKer (B.δ n) y
        vanish a z = T.rec (S.squash₂ _ _) (λ { (b , r , l) → sym unit
          ∙ ThirdPrimitive.Action.detect (π'-comm 5 {A = S₊∙ 7}) f e
            (subst (Period 3 (π'Gr n F.fib)) (sym unit) (send {n = 3} (B.δ n) y a))
            b r (B.natural w b ∙ cong (Double.With.post w F.fib) (sym l ∙ sym (source-degree 4 3 v))
              ∙ cong S.∣_∣₂ (∘∙-assoc v d w) ∙ cong (fst (π'∘∙Hom n v)) z ∙ pres1 (snd (π'∘∙Hom n v)))
            (fst (πₙ'Sⁿ-gen-by-idfun 6 b)) (snd (πₙ'Sⁿ-gen-by-idfun 6 b)) }) exists

    module Right = Along 15
