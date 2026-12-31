{-# OPTIONS --safe --cubical --guardedness #-}
module TodaFibreReflection where

-- A Toda value tests whether the left nullhomotopy lifts to a fibre.
-- The only injectivity condition is precomposition with the suspended
-- right-hand map, in the target of the fibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open S using (∣_∣₂)
open import Cubical.Homotopy.Group.LES using (module π'LES)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation

Reflects : {A B : Pointed₀} (h : A →∙ B) → (E : Pointed₀) → Type₀
Reflects {A} {B} h E = (k : Susp∙ (typ B) →∙ E) →
  ∣ k ∘∙ suspFun∙ (fst h) ∣₂ ≡ ∣ const∙ (Susp∙ (typ A)) E ∣₂ →
  ∣ k ∣₂ ≡ ∣ const∙ (Susp∙ (typ B)) E ∣₂

private
  module Compare {A B C E : Pointed₀} (g : B →∙ C) (h : A →∙ B) (inj : Reflects h E) where
    module J = Variation.Adjunct B E
    module Z = Toda.Bracket (const∙ C E) g h
    r : Z.LeftNull
    r = ΣPathP (refl , sym (rUnit refl))

    module At (p : Z.LeftNull) (q : Z.RightNull) where
      k = J.map (sym p ∙ r)

      abstract
        path : k ∘∙ suspFun∙ (fst h) ≡ Z.representative p q
        path = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) j → on x j i })
          , sym (rUnit refl))
          where
          on : (x : typ A) → (λ i → fst ((sym p ∙ r) i) (fst h x)) ≡ Z.loop p q x
          on x = cong-∙ (λ m → fst m (fst h x)) (sym p) r
            ∙ cong (sym (λ i → fst (p i) (fst h x)) ∙_) (rUnit refl)

        unique : Z.value (p , q) ≡ ∣ const∙ _ _ ∣₂ → T.∥ p ≡ r ∥₁
        unique zero = T.map (λ e → rUnit p ∙ cong (p ∙_) (sym e)
          ∙ assoc p (sym p) r ∙ cong (_∙ r) (rCancel p) ∙ sym (lUnit r))
          (J.null-loop (sym p ∙ r) (inj k (cong ∣_∣₂ path ∙ zero)))

    abstract
      factor : {f : C →∙ E} (t : f ≡ const∙ C E) →
        (p : Toda.Bracket.LeftNull f g h) (q : Z.RightNull) →
        Σ[ k ∈ (Susp∙ (typ B) →∙ E) ] ∣ k ∘∙ suspFun∙ (fst h) ∣₂ ≡ Toda.Bracket.value f g h (p , q)
      factor t p q = R.k , cong ∣_∣₂ (R.path ∙ sym (S₀.representative-natural p q))
        where
        module S₀ = Variation.ReplaceLeft g h t
        module R = At (S₀.left-null p) q

    pull : {f : C →∙ E} (t : f ≡ const∙ C E) → Toda.Bracket.LeftNull f g h
    pull t = cong (_∘∙ g) t ∙ r

    abstract
      unique : {f : C →∙ E} (t : f ≡ const∙ C E) →
        (p : Toda.Bracket.LeftNull f g h) (q : Z.RightNull) →
        Toda.Bracket.value f g h (p , q) ≡ ∣ const∙ _ _ ∣₂ → T.∥ p ≡ pull t ∥₁
      unique {f} t = J (λ f t → (p : Toda.Bracket.LeftNull f g h) (q : Z.RightNull) →
        Toda.Bracket.value f g h (p , q) ≡ ∣ const∙ _ _ ∣₂ → T.∥ p ≡ pull (sym t) ∥₁)
        (λ p q e → T.map (_∙ lUnit r) (At.unique p q e)) (sym t)

module Along {C D E : Pointed₀} (d : D →∙ E) (j : C →∙ D) (t : d ∘∙ j ≡ const∙ C E) where
  private
    at : (x : typ C) → fst d (fst j x) ≡ pt E
    at x i = fst (t i) x

    based : at (pt C) ≡ cong (fst d) (snd j) ∙ snd d
    based = (λ k i → snd (t i) (k ∧ i)) ∙ (λ k i → snd (t (i ∧ ~ k)) i)

  inclusion : C →∙ π'LES.fib d
  fst inclusion x = fst j x , at x
  snd inclusion = cong (fst j (pt C) ,_) based
    ∙ (λ i → snd j i , compPath-filler' (cong (fst d) (snd j)) (snd d) (~ i))

  module Test {A B : Pointed₀} (g : B →∙ C) (h : A →∙ B) (inj : Reflects h E) where
    private module P = Natural.Post d j g h
    module M = Compare g h inj

    private
      abstract
        lifts : (p : P.Source.LeftNull) → P.left-null p ≡ M.pull t →
          inclusion ∘∙ g ≡ const∙ B (π'LES.fib d)
        lifts p e = constantPointed≡ (inclusion ∘∙ g) (funExt path)
          where
          ev : typ B → (B →∙ E) → typ E
          ev x f = fst f x

          agree : (x : typ B) → at (fst g x) ≡ cong (fst d) (λ i → fst (p i) x) ∙ snd d
          agree x = rUnit (at (fst g x)) ∙ sym (cong-∙ (ev x) (cong (_∘∙ g) t) M.r)
            ∙ cong (cong (ev x)) (sym e)
            ∙ cong-∙ (ev x) (∘∙-assoc d j g) (cong (d ∘∙_) p ∙ post∘∙ B d .snd)
            ∙ sym (lUnit _) ∙ cong-∙ (ev x) (cong (d ∘∙_) p) (post∘∙ B d .snd)

          path : (x : typ B) → fst inclusion (fst g x) ≡ pt (π'LES.fib d)
          path x = cong (fst j (fst g x) ,_) (agree x)
            ∙ (λ i → fst (p i) x , compPath-filler' (cong (fst d) (λ k → fst (p k) x)) (snd d) (~ i))

    abstract
      factor : (x : P.Source.Classes) → P.Source.Member x →
        T.∥ Σ[ k ∈ (Susp∙ (typ B) →∙ E) ] ∣ k ∘∙ suspFun∙ (fst h) ∣₂ ≡ P.class-map x ∥₁
      factor x = T.map λ { ((p , q) , e) → let k , u = M.factor t (P.left-null p) q in
        k , u ∙ sym (P.value-natural (p , q)) ∙ cong P.class-map e }

      reflect : (x : P.Source.Classes) → P.Source.Member x →
        P.class-map x ≡ ∣ const∙ _ _ ∣₂ → ∣ inclusion ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂
      reflect x m zero = T.rec (S.squash₂ _ _) (λ { ((p , q) , e) →
        T.rec (S.squash₂ _ _) (λ s → cong ∣_∣₂ (lifts p s))
          (M.unique t (P.left-null p) q (sym (P.value-natural (p , q)) ∙ cong P.class-map e ∙ zero)) }) m
