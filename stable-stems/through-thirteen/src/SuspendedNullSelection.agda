{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedNullSelection where

-- A chosen component of nullhomotopies after suspension need not
-- desuspend. Instead, it orders all the suspended components, so one
-- may take the least component that actually does desuspend.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; lUnit; lCancel; assoc)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; invIso)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevel≃)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HigherStems.TodaNullVariation using (module Adjunct)
open import SuspendedClasses using (S; up∙)
open import SuspensionComposition using (iterate)
import DiagonalNull
import FiniteSelector
open IsGroupHom

private
  module Sign (G : Group₀) where
    module X = GroupStr (snd G)
    sign : ℕ → fst G → fst G
    sign zero v = v
    sign (suc k) v = X.inv (sign k v)

    abstract
      reflect : (k : ℕ) (v : fst G) → sign k v ≡ X.1g → v ≡ X.1g
      reflect zero v p = p
      reflect (suc k) v p = reflect k v (sym (GroupTheory.invInv G (sign k v))
        ∙ cong X.inv p ∙ GroupTheory.inv1g G)

  abstract
    send-sign : {G H : Group₀} (e : GroupHom G H) (k : ℕ) (u : fst G) →
      fst e (Sign.sign G k u) ≡ Sign.sign H k (fst e u)
    send-sign e zero u = refl
    send-sign {G} {H} e (suc k) u = presinv (snd e) (Sign.sign G k u)
      ∙ cong (GroupStr.inv (snd H)) (send-sign e k u)

module Along {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y) where
  G : ℕ → Group₀
  G k = π'Gr (suc (k + n)) (S k Z)
  E : (k : ℕ) → GroupHom (G k) (G (suc k))
  E k = suspMapπ'Hom (suc (k + n))
  raise : (k : ℕ) → GroupHom (G zero) (G k)
  raise zero = idGroupHom
  raise (suc k) = compGroupHom (raise k) (E k)

  F : (k : ℕ) → S k Y →∙ S k Z
  F k = up∙ k f
  R : (k : ℕ) → S₊∙ (suc (k + n)) →∙ S k Y
  R zero = g
  R (suc k) = suspFun∙ (fst (R k))
  Null : ℕ → Type₀
  Null k = F k ∘∙ R k ≡ const∙ _ _
  Component : ℕ → Type₀
  Component k = ∥ Null k ∥₂
  suspend : (k : ℕ) → Null zero → Null k
  suspend zero p = p
  suspend (suc k) p = DiagonalNull.lift (F k) (R k) (suspend k p)

  private
    module A (k : ℕ) = Adjunct (S₊∙ (suc (k + n))) (S k Z)
    delta : (k : ℕ) → Null k → Null k → fst (G k)
    delta k p q = ∣ A.map k (sym p ∙ q) ∣₂

    abstract
      variation : (k : ℕ) (p q : Null zero) →
        delta k (suspend k p) (suspend k q) ≡ Sign.sign (G k) k (fst (raise k) (delta zero p q))
      variation zero p q = refl
      variation (suc k) p q =
        cong ∣_∣₂ (DiagonalNull.Pair.difference (F k) (R k) (suspend k p) (suspend k q))
        ∙ cong (GroupStr.inv (snd (G (suc k))))
          (cong (fst (E k)) (variation k p q) ∙ send-sign (E k) k (fst (raise k) (delta zero p q)))

      trivial : (k : ℕ) (p q : Null k) → ∣ p ∣₂ ≡ ∣ q ∣₂ →
        delta k p q ≡ GroupStr.1g (snd (G k))
      trivial k p q t = T.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂
        (cong (A.map k) (cong (sym p ∙_) (sym r) ∙ lCancel p) ∙ A.unit k))
        (Iso.fun ST.PathIdTrunc₀Iso t)

      equal : (p q : Null zero) → delta zero p q ≡ GroupStr.1g (snd (G zero)) → ∣ p ∣₂ ≡ ∣ q ∣₂
      equal p q t = T.rec (ST.squash₂ _ _)
        (λ r → cong ∣_∣₂ (rUnit p ∙ cong (p ∙_) (sym r)
          ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)))
        (A.null-loop 0 (sym p ∙ q) t)

  abstract
    faithful : (k : ℕ) → isInjective (raise k) → (p q : Component zero) →
      ST.map (suspend k) p ≡ ST.map (suspend k) q → p ≡ q
    faithful k mono = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ p q t → equal p q (mono _ (Sign.reflect (G k) k _
        (sym (variation k p q) ∙ trivial k (suspend k p) (suspend k q) t)))

    chart : (k : ℕ) → Component k → fst (G k) ≃ Component k
    chart k = ST.rec (isOfHLevel≃ 2 ST.squash₂ ST.squash₂) λ p → isoToEquiv (ST.setTruncIso (compIso (invIso (A.comparison k))
      (equivToIso (compPathlEquiv p))))

  module Select (k : ℕ) (mono : isInjective (raise k))
    {m r : ℕ} (source : Fin (suc m) ≃ fst (G zero)) (target : Fin r ≃ fst (G k))
    (base : T.∥ Null zero ∥₁) (origin : Component k) where
    private
      e = compEquiv target (chart k origin)
      read = ST.map (suspend k)
      key : Component zero → ℕ
      key x = fst (invEq e (read x))

      abstract
        separates : (x y : Component zero) → key x ≡ key y → x ≡ y
        separates x y p = faithful k mono x y
          (sym (secEq e (read x)) ∙ cong (fst e) (toℕ-injective p) ∙ secEq e (read y))

    module M = FiniteSelector.Least.At key separates
    minimum : FiniteSelector.Least.Point key
    minimum = M.choose m (T.map (λ p → compEquiv source (chart zero ∣ p ∣₂)) base)

    selected : Component zero
    selected = fst minimum

-- Compare the two suspension towers one step at a time. Including the
-- dimension and target in the path keeps the induction uniform and
-- avoids expanding a long chain of suspension homomorphisms.
module Sphere {n d : ℕ} {Y : Pointed₀} (f : Y →∙ S₊∙ (suc d))
  (g : S₊∙ (suc n) →∙ Y) where
  private
    module A = Along {n = n} f g
    Column = Σ[ i ∈ ℕ ] Σ[ X ∈ Pointed₀ ] GroupHom (A.G 0) (π'Gr i X)
    step : Column → Column
    step (i , X , e) = suc i , Susp∙ (fst X) , compGroupHom e (suspMapπ'Hom {A = X} i)
    column : (k : ℕ) → Column
    column k = suc (k + n) , S k (S₊∙ (suc d)) , A.raise k
    standard : (k : ℕ) → Column
    standard k = k + suc n , S₊∙ (suc (k + d)) , iterate (suc n) d k

    abstract
      same : (k : ℕ) → standard k ≡ column k
      same zero = refl
      same (suc k) = cong step (same k)

  abstract
    mono : (k : ℕ) → isInjective (iterate (suc n) d k) → isInjective (A.raise k)
    mono k = subst (λ (u : Column) → isInjective (snd (snd u))) (same k)
