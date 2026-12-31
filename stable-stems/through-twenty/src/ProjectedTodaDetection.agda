{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectedTodaDetection where

-- With the left null component fixed, resolve the ambiguity on
-- the right by a pair of finite tests. One reads the suspended
-- nullhomotopy in a quotient of the next homotopy group,
-- one reads the bracket value.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import TodaTranslation

private module FixedLeftToda where
  -- With the first nullhomotopy held fixed, the image of the second
  -- nullhomotopy is a coset of the postcomposition homomorphism.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (lCancel; assoc; lUnit)
  import Cubical.HITs.Susp
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open ST using (∣_∣₂)

  module At {n : ℕ} {B C D : Pointed₀}
    (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) where
    module A = TodaTranslation.For f g h
    open A.K public using (LeftNull; RightNull; value)
    G = π'Gr (suc n) D
    H = π'Gr (suc n) C
    post = π'∘∙Hom (suc n) f
    private module U = GroupStr (snd G)

    abstract
      difference : (p : LeftNull) (q r : RightNull) →
        value (p , r) ≡ value (p , q) U.· fst post ∣ A.R.map (sym q ∙ r) ∣₂
      difference p q r = cong ∣_∣₂ (A.difference p p q r)
        ∙ cong (λ w → w U.· (value (p , q) U.· fst post ∣ A.R.map (sym q ∙ r) ∣₂))
          (cong ∣_∣₂ (cong (_∘∙ h') (cong A.L.map (lCancel p) ∙ A.L.unit)
            ∙ constantPointed≡ _ refl))
        ∙ U.·IdL _
        where
        h' : S₊∙ (suc (suc n)) →∙ Cubical.HITs.Susp.Susp∙ (typ B)
        h' = Cubical.HITs.Susp.suspFun∙ (fst h)

      image : (p : LeftNull) (q : RightNull) (u : fst H) →
        T.∥ Σ[ r ∈ RightNull ] value (p , r) ≡ value (p , q) U.· fst post u ∥₁
      image p q = ST.elim (λ _ → isProp→isSet T.squash₁) λ v →
        let s = Iso.inv A.R.comparison v
            e = assoc (sym q) q s ∙ cong (_∙ s) (lCancel q) ∙ sym (lUnit s)
        in T.∣ q ∙ s , difference p q (q ∙ s)
          ∙ cong (λ z → value (p , q) U.· fst post ∣ z ∣₂)
            (cong A.R.map e ∙ Iso.sec A.R.comparison v) ∣₁

open import Cubical.Foundations.HLevels using (isSetΣSndProp; isSet×)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rCancel; lUnit; assoc; symDistr; cong-∙)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (isSetFin; Iso-Fin×Fin-Fin·)
open import Cubical.Data.FinSet.Base using (isFinSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_; ≃-×)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import NullComponents using (Null)
import HigherStems.TodaNullVariation as V
import HigherStems.Toda as Toda
import NullComponents
import DiagonalNull as D

import LeastAttainedComponent as Least
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open IsGroupHom
open ST using (∣_∣₂; ∥_∥₂)

module At {n : ℕ} {B C Z W : Pointed₀} (f : C →∙ Z)
  (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) (a : Susp∙ (typ C) →∙ W)
  {Tg : Group₀} (u : GroupHom (π'Gr (suc n) Z) Tg)
  {Qu : Group₀} (π : GroupHom (π'Gr (suc (suc n)) W) Qu) where
  module A = FixedLeftToda.At f g h
  module R = V.For f g h
  module K = Toda.Bracket f g h
  open A using (RightNull; LeftNull; value; post)
  open K using (Candidate)
  G = π'Gr (suc (suc n)) W
  E = suspMapπ'Hom {A = C} (suc n)
  read = π'∘∙Hom (suc (suc n)) a
  b = suspFun∙ (fst g) ∘∙ suspFun∙ (fst h)
  mark : RightNull → Null (a ∘∙ b)
  mark p = NullComponents.Push.push a b (D.lift g h p)

  project = compGroupHom read π
  Criterion = (x : fst A.H) → isInKer project (fst E x) →
    isInKer u (fst post x) → isInKer post x
  private
    module U = GroupStr (snd Tg)
    module V₀ = GroupStr (snd Qu)
    module L = GroupTheory Qu
    δ : RightNull → RightNull → fst A.H
    δ p q = ∣ R.right-difference p q ∣₂
    abstract
      difference : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
        (t : F b ≡ c) (p q : x ≡ b) →
        sym (cong F p ∙ t) ∙ (cong F q ∙ t) ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
      difference F t p q = cong (_∙ (cong F q ∙ t)) (symDistr (cong F p) t)
        ∙ sym (assoc _ _ _) ∙ cong (sym t ∙_) (assoc _ _ _)
        ∙ cong (λ r → sym t ∙ r ∙ t) (sym (cong-∙ F (sym p) q))

    X = S₊∙ (suc (suc n))
    module K₀ = V.Adjunct X W
    stop = snd (post∘∙ X a)
    coordinate : Null (a ∘∙ b) → RightNull → fst G
    coordinate r p = ∣ K₀.map (sym r ∙ mark p) ∣₂
    abstract
      shift : (r : Null (a ∘∙ b)) (p q : RightNull) →
        coordinate r q ≡ GroupStr._·_ (snd G) (coordinate r p)
          (fst read ∣ V.Adjunct.map X _ (sym (D.lift g h p) ∙ D.lift g h q) ∣₂)
      shift r p q = cong ∣_∣₂
        (cong K₀.map (cong (sym r ∙_) (sym (assoc (mark p) (sym (mark p)) (mark q)
          ∙ cong (_∙ mark q) (rCancel (mark p)) ∙ sym (lUnit (mark q)))) ∙ assoc _ _ _
          ∙ cong ((sym r ∙ mark p) ∙_) (difference (a ∘∙_) stop (D.lift g h p) (D.lift g h q)))
          ∙ TodaTranslation.Adjunction.product X W _ _)
        ∙ cong (GroupStr._·_ (snd G) (coordinate r p))
            (cong ∣_∣₂ (sym (V.Post.natural X a (sym (D.lift g h p) ∙ D.lift g h q))))

      detected : (r : Null (a ∘∙ b)) (p q : RightNull) →
        fst π (coordinate r p) ≡ fst π (coordinate r q) → isInKer project (fst E (δ p q))
      detected r p q t = let x = fst E (δ p q) in sym (L.invInv (fst project x))
        ∙ cong V₀.inv (sym (presinv (snd project) x)
          ∙ cong (fst project) (cong ∣_∣₂ (sym (D.Pair.difference g h p q)))
          ∙ L.·CancelL (fst π (coordinate r p))
             (sym (pres· (snd π) _ _) ∙ cong (fst π) (sym (shift r p q)) ∙ sym t ∙ sym (V₀.·IdR _)))
        ∙ L.inv1g

      tracked : (l : LeftNull) (p q : RightNull) →
        fst u (value (l , p)) ≡ fst u (value (l , q)) → isInKer u (fst post (δ p q))
      tracked l p q e = GroupTheory.·CancelL Tg (fst u (value (l , p)))
        (sym (pres· (snd u) _ _) ∙ cong (fst u) (sym (A.difference l p q))
          ∙ sym e ∙ sym (U.·IdR _))

  module Given {m k : ℕ} (criterion : Criterion)
    (exists : T.∥ RightNull ∥₁) (finite : isFinSet (fst A.H))
    (origin : ∥ Null (a ∘∙ b) ∥₂) (order : fst Qu ≃ Fin m)
    (l : LeftNull) (test : RightNull → Fin k)
    (agrees : (p q : RightNull) → test p ≡ test q →
      fst u (value (l , p)) ≡ fst u (value (l , q))) where
    private
      source : isFinSet ∥ RightNull ∥₂
      source = T.rec isPropIsFinSet
        (λ p → EquivPresIsFinSet (NullComponents.At.chart (g ∘∙ h) ∣ p ∣₂) finite) exists
      labels = compEquiv (ST.setTruncIdempotent≃ (isSet× V₀.is-set isSetFin))
        (compEquiv (≃-× order (Cubical.Foundations.Equiv.idEquiv (Fin k)))
          (isoToEquiv (Iso-Fin×Fin-Fin· {m} {k})))
      module From (r : Null (a ∘∙ b)) where
        pair : RightNull → fst Qu × Fin k
        pair p = fst π (coordinate r p) , test p
        module P = Least.At pair source labels exists
        present : P.Selected → Candidate
        present z = value (l , fst z) , T.∣ (l , fst z) , refl ∣₁

        abstract
          same : (p q : P.Selected) → pair (fst p) ≡ pair (fst q)
          same p q = cong (ST.rec (isSet× V₀.is-set isSetFin) (λ z → z)) (P.same p q)

          candidate : Candidate
          candidate = T.rec→Set (isSetΣSndProp ST.squash₂ (λ _ → T.squash₁)) present
            (λ p q → Σ≡Prop (λ _ → T.squash₁) (R.right-variation l (fst p) (fst q)
              (criterion _ (detected r _ _ (cong fst (same p q)))
                (tracked l _ _ (agrees _ _ (cong snd (same p q)))))))
            P.attained
    abstract
      chosen : Candidate
      chosen = ST.rec (isSetΣSndProp ST.squash₂ (λ _ → T.squash₁)) From.candidate origin
