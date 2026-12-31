{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaSelection where

-- Restrict either indeterminacy of a Toda bracket to specify a class.

module Order where
  -- The ambiguity of a suspended nullhomotopy has exponent bounded
  -- by the exponent downstairs, including at the odd suspensions.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import ThreeByThree using (send; Period)
  open import HigherStems.TodaNullVariation using (module Adjunct)
  open import SuspendedClasses using (S)
  import DiagonalNull
  open import Cubical.HITs.Susp using (suspFun∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import SuspendedClasses using (up∙)

  module Along {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y) where
    G : ℕ → Group₀
    G k = π'Gr (suc (k + n)) (S k Z)
    E : (k : ℕ) → GroupHom (G k) (G (suc k))
    E k = suspMapπ'Hom (suc (k + n))
    F : (k : ℕ) → S k Y →∙ S k Z
    F k = up∙ k f
    R : (k : ℕ) → S₊∙ (suc (k + n)) →∙ S k Y
    R zero = g
    R (suc k) = suspFun∙ (fst (R k))
    Null : ℕ → Type₀
    Null k = F k ∘∙ R k ≡ const∙ _ _
    suspend : (k : ℕ) → Null zero → Null k
    suspend zero p = p
    suspend (suc k) p = DiagonalNull.lift (F k) (R k) (suspend k p)
    module A (k : ℕ) = Adjunct (S₊∙ (suc (k + n))) (S k Z)
    delta : (k : ℕ) → Null k → Null k → fst (G k)
    delta k p q = ∣ A.map k (sym p ∙ q) ∣₂

    abstract
      order : (t k : ℕ) (p q : Null zero) → Period t (G zero) (delta zero p q) →
        Period t (G k) (delta k (suspend k p) (suspend k q))
      order t zero p q h = h
      order t (suc k) p q h = cong (fst s)
          (cong ∣_∣₂ (DiagonalNull.Pair.difference (F k) (R k) (suspend k p) (suspend k q)))
        ∙ IsGroupHom.presinv (snd s) _
        ∙ cong (GroupStr.inv (snd (G (suc k)))) (send {n = t} (E k) _ (order t k p q h))
        ∙ GroupTheory.inv1g (G (suc k))
        where
        s : GroupHom (G (suc k)) (G (suc k))
        s = Torsion.scale (G (suc k)) (π'-comm (suc (k + n))) t

module Selected where
  -- A triple may have indeterminacy while a given family of right
  -- nullhomotopies singles out a unique member. Neither the left
  -- nullhomotopy nor a parameter in the family has to be chosen.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  import TodaTranslation

  module For {n : ℕ} {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) where
    module P = TodaTranslation.For f g h
    open P.K public
    module H = GroupStr (snd (π'Gr (suc n) D))
    post = π'∘∙Hom (suc n) f
    Left : Type₀
    Left = (u : Susp∙ (typ B) →∙ D) → ∣ u ∘∙ suspFun∙ (fst h) ∣₂ ≡ H.1g

    module With {Index : Type₀} (a : Index → RightNull) where
      Right : Type₀
      Right = (i j : Index) → isInKer post ∣ P.R.map (sym (a i) ∙ a j) ∣₂
      read : LeftNull → Index → Classes
      read p i = value (p , a i)
      Realizes : Classes → Type₀
      Realizes x = T.∥ Σ[ p ∈ LeftNull ] Σ[ i ∈ Index ] read p i ≡ x ∥₁

      abstract
        same : Left → Right → (p p′ : LeftNull) (i j : Index) → read p′ j ≡ read p i
        same l r p p′ i j = cong ∣_∣₂ (P.difference p p′ (a i) (a j))
          ∙ cong₂ H._·_ (l (P.L.map (sym p′ ∙ p))) (cong (read p i H.·_) (r i j))
          ∙ H.·IdL _ ∙ H.·IdR _

        choose : Left → Right → T.∥ LeftNull ∥₁ → T.∥ Index ∥₁ → Candidate
        choose l r p i = fst z , T.map (λ { (v , t , e) → (v , a t) , e }) (snd z)
          where
          unique : isProp (Σ Classes Realizes)
          unique (x , s) (y , t) = Σ≡Prop (λ _ → T.squash₁)
            (T.rec2 (ST.squash₂ x y) (λ { (u , b , e) (v , c , d) →
              sym e ∙ same l r v u c b ∙ d }) s t)
          z : Σ Classes Realizes
          z = T.rec2 unique (λ v t → read v t , T.∣ v , t , refl ∣₁) p i

module Degree where
  -- A degree map need not act additively on unstable classes.
  -- After suspension it acts by the corresponding integer. Hence a
  -- normalisation after two degree maps controls Toda variation.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (_≃_; invEquiv; compEquiv)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (suspFun∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open ST using (∣_∣₂; ∥_∥₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HigherStems.TodaNullVariation using (module Adjunct)
  open import HigherStems.ScalarComposition using (degree; target-degree)
  open import HigherStems.SuspendedDegree using (suspended-degree-class)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (Period)
  import DiagonalNull
  import NullComponents as N
  open IsGroupHom

  module Action (m n : ℕ) where
    private
      G = π'Gr (suc m) (S₊∙ (suc (suc n)))
      E = suspMapπ'Hom {A = S₊∙ (suc n)} m

    abstract
      post : (k : ℕ) (u : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
        pos k ℤ[ G ]· fst E ∣ u ∣₂ ≡ fst E ∣ degree n k ∘∙ u ∣₂
      post k u = sym (target-degree u k)
        ∙ cong (ST.map (_∘∙ suspMap m u)) (sym (suspended-degree-class n k))
        ∙ cong ∣_∣₂ (sym (suspend-composite-at n m (degree n k) u))

      twice : (k l : ℕ) (u : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
        ∣ (degree n k ∘∙ degree n l) ∘∙ u ∣₂ ≡ 1π' (suc m) →
        Period (k · l) G (fst E ∣ u ∣₂)
      twice k l u p = multiply G (fst E ∣ u ∣₂) k l
        ∙ cong (pos k ℤ[ G ]·_) (post l u) ∙ post k (degree n l ∘∙ u)
        ∙ cong (fst E) (cong ∣_∣₂ (sym (∘∙-assoc (degree n k) (degree n l) u)) ∙ p)
        ∙ pres1 (snd E)

  module For {m n : ℕ} {B Z : Pointed₀}
    (a : S₊∙ (suc (suc n)) →∙ Z)
    (f : B →∙ S₊∙ (suc n)) (g : S₊∙ (suc m) →∙ B) where
    module P = Selected.For a (suspFun∙ (fst f)) (suspFun∙ (fst g))
    G = π'Gr (suc m) (S₊∙ (suc n))
    H = π'Gr (suc (suc m)) (S₊∙ (suc (suc n)))

    module With (k l : ℕ) {r : ℕ} (e : fst G ≃ Fin r)
      (exists : T.∥ N.Null (f ∘∙ g) ∥₁)
      (origin : ∥ N.Null ((degree n k ∘∙ degree n l) ∘∙ (f ∘∙ g)) ∥₂)
      (vanish : (x : fst H) → Period (k · l) H x → isInKer P.post x) where
      private
        module L = N.Select (degree n k ∘∙ degree n l) (f ∘∙ g)
          (r , T.∣ compEquiv e (invEquiv (SumFin≃Fin r)) ∣₁) e exists origin
        module R = P.With (λ (i : L.Selected) → DiagonalNull.lift f g (fst i))
        module Tgt = GroupStr (snd (π'Gr (suc (suc m)) Z))
        module A = Adjunct (S₊∙ (suc m)) (S₊∙ (suc n))

        abstract
          right : R.Right
          right i j = cong (fst P.post) (cong ∣_∣₂ (DiagonalNull.Pair.difference f g (fst i) (fst j)))
            ∙ presinv (snd P.post) ∣ suspMap (suc m) (A.map (sym (fst i) ∙ fst j)) ∣₂
            ∙ cong Tgt.inv (vanish _ (Action.twice (suc m) n k l
              (A.map (sym (fst i) ∙ fst j)) (L.kernel i j)))
            ∙ GroupTheory.inv1g (π'Gr (suc (suc m)) Z)

      abstract
        choose : P.Left → T.∥ P.LeftNull ∥₁ → P.Candidate
        choose off p = R.choose off right p L.attained
