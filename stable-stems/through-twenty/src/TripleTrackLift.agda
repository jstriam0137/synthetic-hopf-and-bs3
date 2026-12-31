{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleTrackLift where

-- Turn an equality of representatives after three suspensions into
-- a specified component of equalities downstairs. The difference is
-- formed before suspension, so no compatibility of inverse choices
-- is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
import Cubical.HITs.SetTruncation as ST

private module TripleTrackDescent where
  -- The components of nullhomotopies of a composite form a torsor
  -- for the next group. A triple suspension inducing an equivalence
  -- on that group therefore selects the unique compatible component.
  open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; iso)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; retEq; invEq; isEquiv; isPropIsEquiv; equivToIso)
  open import Cubical.Foundations.Path using (compPathlEquiv)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import HigherStems.TodaNullVariation using (module Adjunct)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
  import DiagonalNull as D
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    reverse : (G : Group₀) → fst G ≃ fst G
    reverse G = isoToEquiv (iso i i z z)
      where
      i = GroupStr.inv (snd G)
      z = GroupTheory.invInv G

  module At {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y) where
    private
      S : ℕ → Pointed₀ → Pointed₀
      S 0 X = X
      S (suc k) X = Susp∙ (typ (S k X))

    module A where
      G : ℕ → Group₀
      G k = π'Gr (suc (k + n)) (S k Z)
      E : (k : ℕ) → GroupHom (G k) (G (suc k))
      E k = suspMapπ'Hom (suc (k + n))
      raise : (k : ℕ) → GroupHom (G 0) (G k)
      raise 0 = idGroupHom
      raise (suc k) = compGroupHom (raise k) (E k)

      F : (k : ℕ) → S k Y →∙ S k Z
      F 0 = f
      F (suc k) = suspFun∙ (fst (F k))
      R : (k : ℕ) → S₊∙ (suc (k + n)) →∙ S k Y
      R 0 = g
      R (suc k) = suspFun∙ (fst (R k))
      Null : ℕ → Type₀
      Null k = F k ∘∙ R k ≡ const∙ _ _
      Component : ℕ → Type₀
      Component k = ST.∥ Null k ∥₂
      suspend : (k : ℕ) → Null 0 → Null k
      suspend 0 p = p
      suspend (suc k) p = D.lift (F k) (R k) (suspend k p)
    open A using (Null; Component; G; E; raise; suspend)
    up = ST.map (suspend 3)
    private
      module Lo = Adjunct (S₊∙ (suc n)) Z
      module Hi = Adjunct (S₊∙ (4 + n)) (S 3 Z)
      i = GroupStr.inv (snd (G 3))
      j = GroupStr.inv (snd (G 2))
      E₂ = E 2
      F = raise 3
      lo : Null 0 → Component 0 ≃ fst (G 0)
      lo p = isoToEquiv (ST.setTruncIso (compIso (equivToIso (compPathlEquiv (sym p))) Lo.comparison))
      hi : Null 0 → Component 3 ≃ fst (G 3)
      hi p = isoToEquiv (ST.setTruncIso (compIso (equivToIso (compPathlEquiv (sym (suspend 3 p)))) Hi.comparison))

      abstract
        change : (p q : Null 0) →
          fst (hi p) (up ∣ q ∣₂) ≡ i (fst F (fst (lo p) ∣ q ∣₂))
        change p q =
          cong ∣_∣₂ (D.Pair.difference (A.F 2) (A.R 2) (suspend 2 p) (suspend 2 q))
          ∙ cong i (cong (fst E₂) twice)
          where
          twice : ∣ Adjunct.map (S₊∙ (suc (suc (suc n)))) (S 2 Z)
            (sym (suspend 2 p) ∙ suspend 2 q) ∣₂ ≡ fst (raise 2) (fst (lo p) ∣ q ∣₂)
          twice = cong ∣_∣₂ (D.Pair.difference (A.F 1) (A.R 1) (suspend 1 p) (suspend 1 q))
            ∙ cong j (cong (fst (E 1)) (cong ∣_∣₂ (D.Pair.difference f g p q))
              ∙ presinv (snd (E 1)) (fst (E 0) (fst (lo p) ∣ q ∣₂)))
            ∙ GroupTheory.invInv (G 2) _

        compare : (r : isEquiv (fst F)) (p : Null 0) → isEquiv up
        compare r p = subst isEquiv (funExt (ST.elim (λ _ → ST.isSetPathImplicit) eq)) (snd e)
          where
          e : Component 0 ≃ Component 3
          e = compEquiv (compEquiv (lo p) (fst F , r)) (compEquiv (reverse (G 3)) (invEquiv (hi p)))
          eq : (q : Null 0) → fst e ∣ q ∣₂ ≡ up ∣ q ∣₂
          eq q = cong (invEq (hi p)) (sym (change p q)) ∙ retEq (hi p) _

    abstract
      descent : isEquiv (fst (raise 3)) → T.∥ Null 0 ∥₁ → isEquiv up
      descent r = T.rec (isPropIsEquiv up) (compare r)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; isEquiv)
open import Cubical.Homotopy.Group.Base using (∙Π; -Π; ∙Π-lCancel; ∙Π-rCancel; ∙Π-lUnit; ∙Π-rUnit; ∙Π-assoc)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isHom-suspMap)

open ST using (∣_∣₂)

module Over (normalize : {X : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ X) →
    suspFun∙ (fst f) ≡ suspMap n f) {n : ℕ} {X : Pointed₀} where
  Map = S₊∙ (suc n) →∙ X
  E : Map → S₊∙ (4 + n) →∙ Susp∙ (typ (Susp∙ (typ (Susp∙ (typ X)))))
  E f = suspMap (2 + n) (suspMap (suc n) (suspMap n f))
  literal : Map → S₊∙ (4 + n) →∙ Susp∙ (typ (Susp∙ (typ (Susp∙ (typ X)))))
  literal f = suspFun∙ (fst (suspFun∙ (fst (suspFun∙ (fst f)))))

  abstract
    convert : (f : Map) → literal f ≡ E f
    convert f = normalize (2 + n) (suspFun∙ (fst (suspFun∙ (fst f))))
      ∙ cong (suspMap (2 + n)) (normalize (suc n) (suspFun∙ (fst f))
        ∙ cong (suspMap (suc n)) (normalize n f))

    add : (f g : Map) → E (∙Π f g) ≡ ∙Π (E f) (E g)
    add f g = cong (suspMap (2 + n)) (cong (suspMap (suc n)) (isHom-suspMap n f g)
        ∙ isHom-suspMap (suc n) (suspMap n f) (suspMap n g))
      ∙ isHom-suspMap (2 + n) (suspMap (suc n) (suspMap n f)) (suspMap (suc n) (suspMap n g))

  module Pair (x y : Map) where
    private
      d : Map → Map
      d z = ∙Π z (-Π y)
      module D (z : Map) = TripleTrackDescent.At {n = n} (d z) (idfun∙ _)
      module A = D.A x
      module B = D.A y

      abstract
        same : B.Null 0
        same = ∘∙-idˡ (d y) ∙ ∙Π-rCancel y

        high : E x ≡ E y → A.Null 3
        high e = cong (_∘∙ A.R 3) (convert (d x) ∙ add x (-Π y)
          ∙ cong (λ z → ∙Π z (E (-Π y))) e
          ∙ sym (add y (-Π y)) ∙ sym (convert (d y))) ∙ B.suspend 3 same

        recover : A.Null 0 → x ≡ y
        recover p = sym (∙Π-rUnit x) ∙ cong (∙Π x) (sym (∙Π-lCancel y))
          ∙ ∙Π-assoc x (-Π y) y ∙ cong (λ z → ∙Π z y) (sym (∘∙-idˡ (d x)) ∙ p)
          ∙ ∙Π-lUnit y

    abstract
      choose : isEquiv (fst (A.raise 3)) → ∣ x ∣₂ ≡ ∣ y ∣₂ → E x ≡ E y → ST.∥ x ≡ y ∥₂
      choose r e p = ST.map recover (invEq (D.up x , D.descent x r
        (Iso.fun ST.PathIdTrunc₀Iso (cong (ST.map (λ z → d z ∘∙ idfun∙ _)) e
          ∙ cong ∣_∣₂ same))) ∣ high p ∣₂)
