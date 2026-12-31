{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteDivision where

-- An elementary determinant trick. If a scalar D covers a
-- finitely generated subgroup, we obtain a single integer which
-- multiplies every element of that subgroup to a preimage.
-- Eliminate a generator using 1 − a·D. This needs neither a basis
-- of the subgroup nor a decision procedure for its relations.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (multₗHom; subtrGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·ℤ; distrℤ·)
open import GeneratedFrames using (Free; Generated)
open IsGroupHom

Ab = AbGroup ℓ-zero

module For (V : Ab) (m : ℤ) where
  private
    module A = AbGroupStr (snd V)
    D = multₗHom V m
    d = fst D
    scale : ℤ → fst V → fst V
    scale a = fst (multₗHom V a)

  Covers : {W : Ab} → AbGroupHom W V → Type
  Covers {W} g = (x : fst W) → T.∥ Σ[ y ∈ fst W ] d (fst g y) ≡ fst g x ∥₁

  ScalarOn : {W : Ab} → AbGroupHom W V → Type
  ScalarOn {W} g = Σ[ a ∈ ℤ ] ((x : fst W) → d (scale a (fst g x)) ≡ fst g x)

  private
    module Z = AbGroupStr (snd ℤAbGroup)
    times = fst (multₗHom ℤAbGroup m)

    value : fst V → AbGroupHom ℤAbGroup V
    value x = (λ k → scale k x) , makeIsGroupHom (distrℤ· (AbGroup→Group V) x)

    extend : {W : Ab} (g : AbGroupHom ℤAbGroup W) (t : ℤ) →
      fst g t ≡ fst (multₗHom W t) (fst g (pos 1))
    extend g t = cong (fst g) (sym (rUnitℤ·ℤ t)) ∙ homPresℤ· g (pos 1) t

    module Step (n : ℕ) (g : AbGroupHom (Free (suc n)) V) (c : Covers g) where
      W = Free n
      module B = AbGroupStr (snd W)
      z = B.0g
      line : AbGroupHom ℤAbGroup V
      line = compGroupHom ((λ a → a , z) , makeIsGroupHom
        (λ x y i → AbGroupStr._+_ (snd ℤAbGroup) x y , sym (B.+IdR z) i)) g
      v = fst line (pos 1)
      rest : AbGroupHom W V
      rest = compGroupHom ((λ w → pos 0 , w) , makeIsGroupHom (λ _ _ → refl)) g
      r = fst rest

      expand : (a : ℤ) (w : fst W) → fst g (a , w) ≡ scale a v A.+ r w
      expand a w = cong (fst g) (λ i → sym (AbGroupStr.+IdR (snd ℤAbGroup) a) i , sym (B.+IdL w) i)
        ∙ pres· (snd g) (a , z) (pos 0 , w)
        ∙ cong (A._+ r w) (extend line a)

      module Reduce (a : ℤ) (t : fst W) (q : d (fst g (a , t)) ≡ v) where
        H = subtrGroupHom V V idGroupHom (compGroupHom (multₗHom V a) D)
        h = fst H

        first : h v ≡ d (r t)
        first = cong (A._- d (scale a v)) (sym q ∙ cong d (expand a t) ∙ pres· (snd D) _ _
            ∙ A.+Comm _ _)
          ∙ sym (A.+Assoc _ _ _) ∙ cong (d (r t) A.+_) (A.+InvR _) ∙ A.+IdR _

        -- H carries the whole span into the smaller span.
        project : (x : fst (Free (suc n))) → Σ[ w ∈ fst W ] r w ≡ h (fst g x)
        project (b , w) = fst (multₗHom W b) (fst (multₗHom W m) t) B.+
          fst (subtrGroupHom W W idGroupHom (compGroupHom (multₗHom W a) (multₗHom W m))) w ,
          pres· (snd rest) _ _ ∙ cong₂ A._+_
            (homPresℤ· rest _ b ∙ cong (scale b) (homPresℤ· rest t m ∙ sym first)
              ∙ sym (homPresℤ· H v b))
            (pres· (snd rest) w _ ∙ cong (r w A.+_) (presinv (snd rest) _
              ∙ cong A.-_ (homPresℤ· rest _ m ∙ cong d (homPresℤ· rest w a))))
          ∙ sym (pres· (snd H) (scale b v) (r w)) ∙ cong h (sym (expand b w))

        recover : (x y : fst V) → d y ≡ h x → d (scale a x A.+ y) ≡ x
        recover x y p = pres· (snd D) _ _ ∙ cong (d (scale a x) A.+_) p
          ∙ A.+Comm _ _ ∙ sym (A.+Assoc _ _ _)
          ∙ cong (x A.+_) (A.+InvL _) ∙ A.+IdR x

        smaller : Covers rest
        smaller w = T.map (λ { (x , p) → (fst (multₗHom W a) w B.+ fst (project x)) ,
          cong d (pres· (snd rest) _ _ ∙ cong₂ A._+_ (homPresℤ· rest w a) (snd (project x)))
          ∙ recover (r w) (h (fst g x)) (sym (homPresℤ· H (fst g x) m) ∙ cong h p) })
          (c (pos 0 , w))

        restore : ScalarOn rest → ScalarOn g
        restore (b , e) = a Z.+ fst (multₗHom ℤAbGroup b) (pos 1 Z.- times a) , proof
          where
          proof : (x : fst (Free (suc n))) →
            d (scale (a Z.+ fst (multₗHom ℤAbGroup b) (pos 1 Z.- times a)) (fst g x)) ≡ fst g x
          proof x = cong d (pres· (snd u) a _ ∙ cong (scale a y A.+_)
            (homPresℤ· u _ b ∙ cong (scale b) (pres· (snd u) (pos 1) _
              ∙ cong₂ A._+_ (A.+IdR y) (presinv (snd u) _ ∙ cong A.-_ (homPresℤ· u a m)))))
            ∙ recover y (scale b (h y)) (cong (λ z → d (scale b z)) (sym (snd (project x)))
              ∙ e (fst (project x)) ∙ snd (project x))
            where
            y = fst g x
            u = value y

    one : (g : AbGroupHom ℤAbGroup V) (a : ℤ) → d (fst g a) ≡ fst g (pos 1) → ScalarOn g
    one g a p = a , λ t →
      cong (λ z → d (scale a z)) (extend g t)
      ∙ homPresℤ· (compGroupHom (multₗHom V a) D) v t
      ∙ cong (scale t) (cong d (sym (extend g a)) ∙ p)
      ∙ sym (extend g t)
      where v = fst g (pos 1)

  solve : (n : ℕ) (g : AbGroupHom (Free n) V) → Covers g → T.∥ ScalarOn g ∥₁
  solve zero g c = T.map (λ { (a , p) → one g a p }) (c (pos 1))
  solve (suc n) g c = T.rec T.squash₁ (λ { ((a , t) , q) →
    T.map (S.Reduce.restore a t q) (solve n S.rest (S.Reduce.smaller a t q)) })
    (c (pos 1 , S.z))
    where module S = Step n g c

  scalar : {W : Ab} (g : AbGroupHom W V) → Generated W → Covers g → T.∥ ScalarOn g ∥₁
  scalar {W} g gen c = T.rec T.squash₁ run gen
    where
    run : (Σ[ n ∈ ℕ ] Σ[ f ∈ AbGroupHom (Free n) W ] Cubical.Algebra.Group.Morphisms.isSurjective f) →
      T.∥ ScalarOn g ∥₁
    run (n , f , onto) = T.map finish (solve n (compGroupHom f g) cover)
      where
      cover : Covers (compGroupHom f g)
      cover x = T.rec T.squash₁ (λ { (y , p) → T.map
        (λ { (z , q) → z , cong (λ v → d (fst g v)) q ∙ p }) (onto y) }) (c (fst f x))
      finish : ScalarOn (compGroupHom f g) → ScalarOn g
      finish (s , e) = s , λ w → T.rec (A.is-set _ _) (λ { (x , p) →
        cong (λ y → d (scale s (fst g y))) (sym p) ∙ e x ∙ cong (fst g) p }) (onto w)

  InverseOn : {W : Ab} → AbGroupHom W V → Type
  InverseOn {W} g = Σ[ h ∈ AbGroupHom V V ] ((x : fst W) → d (fst h (fst g x)) ≡ fst g x)

  finite : {W : Ab} (g : AbGroupHom W V) → Generated W → Covers g → T.∥ InverseOn g ∥₁
  finite g gen c = T.map (λ { (a , e) → multₗHom V a , e }) (scalar g gen c)
