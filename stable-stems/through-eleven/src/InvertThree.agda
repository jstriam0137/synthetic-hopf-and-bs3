{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InvertThree where

-- A small model of A[1/3]. An element is an eventually compatible
-- sequence modulo eventual equality. Division by three is a shift,
-- and the coefficient map detects all elements of order two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; pred-≤-pred; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Binary.Base using (module BinaryRelation)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; makeAbGroup; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open IsGroupHom

private
  Tail : (ℕ → Type₀) → Type₀
  Tail P = T.∥ Σ[ m ∈ ℕ ] ((n : ℕ) → m ≤ n → P n) ∥₁

  from-start : {P : ℕ → Type₀} → ((n : ℕ) → P n) → Tail P
  from-start p = T.∣ 0 , (λ n _ → p n) ∣₁

  both : {P R S : ℕ → Type₀} → ((n : ℕ) → P n → R n → S n) → Tail P → Tail R → Tail S
  both f = T.map2 λ { (i , p) (j , q) → (i + j) ,
    λ n e → f n (p n (≤-trans (j , +-comm j i) e)) (q n (≤-trans (i , refl) e)) }

  on-tail : {P R : ℕ → Type₀} → ((n : ℕ) → P n → R n) → Tail P → Tail R
  on-tail f = T.map λ { (i , p) → i , λ n r → f n (p n r) }

module At (A : AbGroup ℓ-zero) where
  private
    G = AbGroup→Group A
    module B = GroupStr (snd G)
    triple : fst A → fst A
    triple x = x B.· (x B.· x)
    triple-hom : GroupHom G G
    fst triple-hom = triple
    snd triple-hom = subst (λ f → IsGroupHom (snd G) f (snd G))
      (funExt (λ x → cong (λ y → x B.· (x B.· y)) (B.·IdR x))) (snd (multₗHom A (pos 3)))

    Sequence = Σ[ u ∈ (ℕ → fst A) ] Tail (λ n → triple (u n) ≡ u (suc n))
    R : Sequence → Sequence → Type₀
    R u v = Tail (λ n → fst u n ≡ fst v n)

    equiv : BinaryRelation.isEquivRel R
    BinaryRelation.isEquivRel.reflexive equiv x = from-start λ _ → refl
    BinaryRelation.isEquivRel.symmetric equiv x y = on-tail λ _ → sym
    BinaryRelation.isEquivRel.transitive equiv x y z = both λ _ → _∙_

    L = Sequence Q./ R
    start : Sequence
    start = (λ _ → B.1g) , from-start (λ _ → pres1 (snd triple-hom))
    add : Sequence → Sequence → Sequence
    fst (add u v) n = fst u n B.· fst v n
    snd (add u v) = both (λ n p q → pres· (snd triple-hom) (fst u n) (fst v n)
      ∙ cong₂ B._·_ p q) (snd u) (snd v)
    neg : Sequence → Sequence
    fst (neg u) n = B.inv (fst u n)
    snd (neg u) = on-tail (λ n p → presinv (snd triple-hom) (fst u n) ∙ cong B.inv p) (snd u)

    sum : L → L → L
    sum = Q.rec2 Q.squash/ (λ u v → Q.[ add u v ])
      (λ a b c p → Q.eq/ _ _ (on-tail (λ n → cong (B._· fst c n)) p))
      (λ a b c p → Q.eq/ _ _ (on-tail (λ n → cong (fst a n B.·_)) p))
    minus : L → L
    minus = Q.rec Q.squash/ (λ u → Q.[ neg u ]) (λ u v p → Q.eq/ _ _ (on-tail (λ _ → cong B.inv) p))

    equal : {u v : Sequence} → ((n : ℕ) → fst u n ≡ fst v n) → Q.[_] {R = R} u ≡ Q.[ v ]
    equal f = Q.eq/ _ _ (from-start f)

  coefficients : AbGroup ℓ-zero
  coefficients = makeAbGroup Q.[ start ] sum minus Q.squash/
    (Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ u v w → equal λ n → B.·Assoc (fst u n) (fst v n) (fst w n))
    (Q.elimProp (λ _ → Q.squash/ _ _) λ u → equal λ n → B.·IdR (fst u n))
    (Q.elimProp (λ _ → Q.squash/ _ _) λ u → equal λ n → B.·InvR (fst u n))
    (Q.elimProp2 (λ _ _ → Q.squash/ _ _) λ u v → equal λ n → AbGroupStr.+Comm (snd A) (fst u n) (fst v n))

  private
    shift : (ℕ → fst A) → ℕ → fst A
    shift u zero = B.1g
    shift u (suc n) = u n
    later : {u v : ℕ → fst A} → Tail (λ n → u n ≡ v n) → Tail (λ n → shift u n ≡ shift v n)
    later = T.map λ { (m , p) → suc m ,
      λ { zero e → Empty.rec (¬-<-zero e) ; (suc n) e → p n (pred-≤-pred e) } }
    step : Sequence → Sequence
    fst (step u) = shift (fst u)
    snd (step u) = T.map (λ { (m , p) → suc m ,
      λ { zero e → Empty.rec (¬-<-zero e) ; (suc n) e → p n (pred-≤-pred e) } }) (snd u)
    third : L → L
    third = Q.rec Q.squash/ (λ u → Q.[ step u ]) (λ u v e → Q.eq/ _ _ (later {fst u} {fst v} e))

    split : Iso L L
    Iso.fun split x = sum x (sum x x)
    Iso.inv split = third
    Iso.sec split = Q.elimProp (λ _ → Q.squash/ _ _) λ u → Q.eq/ _ _ (snd (step u))
    Iso.ret split = Q.elimProp (λ _ → Q.squash/ _ _) λ u → Q.eq/ _ _ (T.map
      (λ { (m , p) → suc m , λ { zero e → Empty.rec (¬-<-zero e) ; (suc n) e → p n (pred-≤-pred e) } }) (snd u))

    run : fst A → ℕ → fst A
    run x zero = x
    run x (suc n) = triple (run x n)
    record-at : fst A → Sequence
    record-at x = run x , from-start (λ _ → refl)
    combine : (x y : fst A) (n : ℕ) → run (x B.· y) n ≡ run x n B.· run y n
    combine x y zero = refl
    combine x y (suc n) = cong triple (combine x y n) ∙ pres· (snd triple-hom) (run x n) (run y n)

  unit : GroupHom G (AbGroup→Group coefficients)
  fst unit x = Q.[ record-at x ]
  snd unit = makeIsGroupHom (λ x y → equal (combine x y))

  abstract
    invertible : isEquiv (λ x → sum x (sum x x))
    invertible = isoToIsEquiv split

    detect : (x : fst A) → pos 2 ℤ[ G ]· x ≡ B.1g → fst unit x ≡ Q.[ start ] → x ≡ B.1g
    detect x two p = T.rec (B.is-set _ _) (λ { (m , q) → sym (fix m) ∙ q m ≤-refl })
      (Q.effective (λ _ _ → T.squash₁) equiv (record-at x) start p)
      where
      fix : (n : ℕ) → run x n ≡ x
      fix zero = refl
      fix (suc n) = cong triple (fix n) ∙ cong (x B.·_) (cong (x B.·_) (sym (B.·IdR x)) ∙ two) ∙ B.·IdR x
