{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesOnSix where

private
  module JamesProductRestriction where
    -- A nullhomotopy on the product extends over the second James
    -- stage. The only correction is a loop-valued map on the axes,
    -- and every such map extends over the whole product.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Path using (Square→compPath)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪; fold⋁)
    import Cubical.HITs.Pushout as P

    private
      module Glue {A : Type₀} (a : A) where
        L = a ≡ a

        coincide : lUnit (refl {x = a}) ≡ rUnit refl
        coincide = lUnit _ ∙ Square→compPath {A = L}
          {p = refl} {q = rUnit refl} {r = refl} {s = lUnit refl}
          (λ i j k → lUnit-filler (refl {x = a}) i j k) ∙ sym (lUnit _)

        Left : (x y : L) → refl ≡ y → x ≡ x ∙ y
        Left x y r = rUnit x ∙ cong (x ∙_) r

        Right : (x y : L) → refl ≡ x → y ≡ x ∙ y
        Right x y p = lUnit y ∙ cong (_∙ y) p

        seam : (x : L) (p : refl ≡ x) (y : L) (q : x ≡ y) →
          PathP (λ i → q i ≡ x ∙ y) (Left x y (p ∙ q)) (Right x y p)
        seam x p = J (λ u r → (v : L) (t : u ≡ v) →
          PathP (λ i → t i ≡ u ∙ v) (Left u v (r ∙ t)) (Right u v r))
          (λ v t → J (λ v t → PathP (λ i → t i ≡ refl ∙ v) (Left refl v (refl ∙ t)) (Right refl v refl))
            (cong (Left refl refl) (sym (rUnit refl)) ∙ cong (_∙ refl) (sym coincide)) t) p

    module On (X : Pointed₀) where
      W = X ⋁ X
      B = typ X × typ X
      j = ⋁↪ {A = X} {B = X}
      V = P.Pushout j fold⋁
      private
        E : Pointed₀ → Type₀
        E Z = (u : W → typ Z) → pt Z ≡ u (P.inl (pt X)) →
          Σ[ v ∈ (B → typ Z) ] ((w : W) → u w ≡ v (j w))

        module Extend {A : Type₀} (a : A) where
          open Glue a
          pointed : E (L , refl)
          fst (pointed u p) (x , y) = u (P.inl x) ∙ u (P.inr y)
          snd (pointed u p) (P.inl x) = Left _ _ (p ∙ cong u (P.push tt))
          snd (pointed u p) (P.inr y) = Right _ _ p
          snd (pointed u p) (P.push tt i) = seam _ p _ (cong u (P.push tt)) i

          unbased : (u : W → L) → Σ[ v ∈ (B → L) ] ((w : W) → u w ≡ v (j w))
          unbased u = subst E (isHomogeneousPath A refl (u (P.inl (pt X)))) pointed u refl

      module Contract {A : Type₀} (a : A) (f : V → A)
                      (p : (x : B) → f (P.inl x) ≡ a) where
        private
          q : (x : typ X) → f (P.inr x) ≡ a
          q x = cong f (sym (P.push (P.inl x))) ∙ p (x , pt X)

          edge : (w : W) → f (P.inl (j w)) ≡ a
          edge w = cong f (P.push w) ∙ q (fold⋁ w)
          e = Extend.unbased a (λ w → sym (p (j w)) ∙ edge w)

          corrected : (x : B) → f (P.inl x) ≡ a
          corrected x = p x ∙ fst e x

          restriction : (w : W) → corrected (j w) ≡ edge w
          restriction w = cong (p (j w) ∙_) (sym (snd e w))
            ∙ assoc (p (j w)) (sym (p (j w))) (edge w)
            ∙ cong (_∙ edge w) (rCancel (p (j w))) ∙ sym (lUnit (edge w))

          along : (w : W) → PathP (λ i → f (P.push w i) ≡ a) (corrected (j w)) (q (fold⋁ w))
          along w = subst (λ u → PathP (λ i → f (P.push w i) ≡ a) u (q (fold⋁ w)))
            (sym (restriction w)) (λ i → compPath-filler' (cong f (P.push w)) (q (fold⋁ w)) (~ i))

        abstract
          contract : (z : V) → f z ≡ a
          contract (P.inl x) = corrected x
          contract (P.inr x) = q x
          contract (P.push w i) = along w i

      abstract
        compare : {A : Type₀} {a : A} (f g : V → a ≡ a) →
          ((x : B) → f (P.inl x) ≡ g (P.inl x)) → (z : V) → f z ≡ g z
        compare f g p z = rUnit (f z) ∙ cong (f z ∙_) (sym (lCancel (g z)))
          ∙ assoc (f z) (sym (g z)) (g z) ∙ cong (_∙ g z) (K.contract z) ∙ sym (lUnit (g z))
          where
          module K = Contract refl (λ t → f t ∙ sym (g t))
            (λ x → cong (_∙ sym (g (P.inl x))) (p x) ∙ rCancel (g (P.inl x)))

-- Two maps from ΩS⁶ into a loop space agree on π₁₃ as soon as
-- they agree on the two-letter product of suspension units.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed; merid)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.James.Inductive.Base as W
import Cubical.HITs.James.LoopSuspEquiv as Loop
import Cubical.HITs.James.Base as Words
import Cubical.HITs.SequentialColimit as Colim
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import HopfKernel.JamesStage using (module Cell)

X = S₊∙ 5
A = Ω (S₊∙ 6)
σ = toSuspPointed X
pair : S₊ 5 → S₊ 5 → typ A
pair x y = fst σ x ∙ fst σ y

private
  module C = Cell (S₊∙ 4)
  conn = isConnectedSubtr 2 4 (sphereConnected 5)
  module Read = C.LoopComparison 5 (sphereConnected 5) conn
  module R = JamesProductRestriction.On X
  code = Loop.Code X conn
  enc = Loop.ΩΣ≃J X conn
  j = C.Stage.𝕁₂≃P[X×X←X⋁X→X]
  two : typ X → typ X → C.Stage.𝕁 2
  two x y = x W.∷ (y W.∷ W.[])
  read : C.Stage.𝕁 2 → typ A
  read v = fst Read.∞≃Ω (Colim.incl v)
  stage : Pointed₀
  stage = C.C , P.inr (pt X)
  cell : stage →∙ A
  cell = Read.cell→Ω , Read.bottom-is-suspension-unit (pt X) ∙ snd σ

  abstract
    letter : (x : typ X) (v : Words.James X) → subst code (fst σ x) v ≡ x Words.∷ v
    letter x v = substComposite code (merid x) (sym (merid (pt X))) v
      ∙ cong (subst code (sym (merid (pt X))))
        (uaβ (_ , Loop.isEquiv∷ X conn x) v ∙ Words.unit (x Words.∷ v)
          ∙ sym (uaβ (_ , Loop.isEquiv∷ X conn (pt X)) (x Words.∷ v)))
      ∙ subst⁻Subst code (merid (pt X)) _

    encoded : (x y : typ X) → fst enc (pair x y) ≡ y Words.∷ x Words.∷ Words.[]
    encoded x y = substComposite code (fst σ x) (fst σ y) Words.[]
      ∙ cong (subst code (fst σ y)) (letter x Words.[]) ∙ letter y _

    product : (x y : typ X) → read (invEq j (P.inl (x , y))) ≡ pair y x
    product x y = cong read (retEq j (two x y))
      ∙ cong (invEq enc) ((λ i → transportRefl x i Words.∷ transportRefl y i Words.∷ Words.[])
        ∙ sym (encoded y x)) ∙ retEq enc _

module On (Y : Pointed₀) (f g : A →∙ Ω Y)
          (p : (x y : typ X) → fst f (pair x y) ≡ fst g (pair x y)) where
  private
    along : (z : R.V) → fst f (read (invEq j z)) ≡ fst g (read (invEq j z))
    along = R.compare (λ z → fst f (read (invEq j z))) (λ z → fst g (read (invEq j z)))
      (λ { (x , y) → cong (fst f) (product x y) ∙ p y x ∙ cong (fst g) (sym (product x y)) })

    abstract
      at : (t : typ stage) → fst f (fst cell t) ≡ fst g (fst cell t)
      at t = let v = fst C.C≃J₂ t
             in cong (fst f) (sym (cong read (retEq j v))) ∙ along (fst j v)
                ∙ cong (fst g) (cong read (retEq j v))

      step : (v : π' 13 stage) →
        fst (π'∘∙Hom 12 f) (fst (π'∘∙Hom 12 cell) v) ≡ fst (π'∘∙Hom 12 g) (fst (π'∘∙Hom 12 cell) v)
      step = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (λ t → at (fst u t))))

  abstract
    compare : (x : π' 13 A) → fst (π'∘∙Hom 12 f) x ≡ fst (π'∘∙Hom 12 g) x
    compare x = T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (fst (π'∘∙Hom 12 f)) (sym t) ∙ step v ∙ cong (fst (π'∘∙Hom 12 g)) t })
      (post-surjective 12 cell (isConnectedFunSubtr 14 1 _ Read.cell→Ω-connected) x)
