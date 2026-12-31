{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryFlagChart where

-- A vector outside the image adjoins a new binary factor to
-- any injective chart lying in the image. No quotient group,
-- choice of lift, or splitting of the filtration is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; idIso; compIso)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim; ℤ/2-rec)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import CyclicStabilization using (combine)
open IsGroupHom

Bit = ℤGroup/ 2
Plane = DirProd Bit Bit
Triple = DirProd Bit Plane
Four = DirProd Bit Triple

Two : Group₀ → Type
Two G = (x : fst G) → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)

Outside : {G H : Group₀} → GroupHom H G → fst G → Type
Outside {G} {H} p x = (u : fst H) → ¬ (x ≡ fst p u)

Inside : {G H K : Group₀} → GroupHom H G → GroupHom K G → Type
Inside {G} {H} {K} p f = (u : fst K) → isInIm p (fst f u)

abstract
  weaken : {G H J K : Group₀} (p : GroupHom H G) (q : GroupHom J H) (f : GroupHom K G) →
    Inside (compGroupHom q p) f → Inside p f
  weaken p q f h u = T.map (λ { (v , e) → fst q v , e }) (h u)

module Over {G : Group₀} (c : Comm G) (two : Two G) where
  module A = GroupStr (snd G)
  line : fst G → GroupHom Bit G
  fst (line x) = ℤ/2-rec A.1g x
  snd (line x) = makeIsGroupHom (ℤ/2-elim (ℤ/2-elim (sym (A.·IdL A.1g)) (sym (A.·IdL x)))
    (ℤ/2-elim (sym (A.·IdR x)) (sym (two x))))

  abstract
    base : (x : fst G) → ¬ (x ≡ A.1g) → isInjective (line x)
    base x live = ℤ/2-elim {A = λ i → isInKer (line x) i → i ≡ fzero}
      (λ _ → refl) (λ e → Empty.rec (live e))

    at : {H : Group₀} (p : GroupHom H G) (x : fst G) → isInIm p x → Inside p (line x)
    at {H} p x h = ℤ/2-elim {A = λ i → isInIm p (fst (line x) i)}
      T.∣ GroupStr.1g (snd H) , pres1 (snd p) ∣₁ h

  module Adjoin {K : Group₀} (x : fst G) (f : GroupHom K G) where
    g = combine c (line x) f
    module B = GroupStr (snd K)
    abstract
      first : fst g (fone , B.1g) ≡ x
      first = cong (x A.·_) (pres1 (snd f)) ∙ A.·IdR _

      rest : (i : fst K) → fst g (fzero , i) ≡ fst f i
      rest i = A.·IdL _

      inside : {H : Group₀} (p : GroupHom H G) → isInIm p x → Inside p f → Inside p g
      inside {H} p h k (i , v) = T.map2 (λ { (a , r) (b , s) →
        GroupStr._·_ (snd H) a b , pres· (snd p) _ _ ∙ cong₂ A._·_ r s }) (at p x h i) (k v)

      injects : {H : Group₀} (p : GroupHom H G) → Outside p x →
        Inside p f → isInjective f → isInjective g
      injects p out in-f mono (i , v) = ℤ/2-elim
        {A = λ j → isInKer g (j , v) → (j , v) ≡ (fzero , B.1g)}
        (λ e → ≡-× refl (mono v (sym (A.·IdL _) ∙ e)))
        (λ e → Empty.rec (T.rec Empty.isProp⊥ (λ { (u , q) → out u
          (sym (A.·IdR x) ∙ cong (x A.·_) (sym (two (fst f v))) ∙ A.·Assoc _ _ _
           ∙ cong (A._· fst f v) e ∙ A.·IdL _ ∙ sym q) }) (in-f v))) i

i j k l : fst Four
i = fone , fzero , fzero , fzero
j = fzero , fone , fzero , fzero
k = fzero , fzero , fone , fzero
l = fzero , fzero , fzero , fone

private
  space : Iso (fst Four) (Fin 16)
  space = compIso (prodIso idIso (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2}))
    (Iso-Fin×Fin-Fin· {2} {4}))) (Iso-Fin×Fin-Fin· {2} {8})

module Chart {G : Group₀} (c : Comm G) (two : Two G) (x y z w : fst G) where
  open Over {G} c two
  module Z = Adjoin z (line w)
  module Y = Adjoin y Z.g
  module X = Adjoin x Y.g
  f = X.g

  abstract
    first : fst f i ≡ x
    first = X.first

    second : fst f j ≡ y
    second = X.rest _ ∙ Y.first

    third : fst f k ≡ z
    third = X.rest _ ∙ Y.rest _ ∙ Z.first

    fourth : fst f l ≡ w
    fourth = X.rest _ ∙ Y.rest _ ∙ Z.rest _

    injects : {H J K : Group₀} (p : GroupHom H G) (q : GroupHom J H) (r : GroupHom K J) →
      let u = compGroupHom q p ; v = compGroupHom r u in
      Outside p x → isInIm p y → Outside u y → isInIm u z → Outside v z →
      isInIm v w → ¬ (w ≡ A.1g) → isInjective f
    injects p q r px py qy qz rz rw live =
      let u = compGroupHom q p
          v = compGroupHom r u
          at-w = at v w rw
          at-z = Z.inside u qz (weaken u r (line w) at-w)
      in X.injects p px (Y.inside p py (weaken p q Z.g at-z))
           (Y.injects u qy at-z (Z.injects v rz at-w (base w live)))

    onto : isInjective f → Bound 16 (fst G) → isSurjective f
    onto mono bound a = T.map (λ { (v , t) → Iso.inv space v , t })
      (exhausts bound (λ v → fst f (Iso.inv space v))
        (λ {u} {v} e → sym (Iso.sec space u)
          ∙ cong (Iso.fun space) (isInjective→isMono f mono e) ∙ Iso.sec space v) a)

  chart : isInjective f → Bound 16 (fst G) → GroupEquiv Four G
  chart mono bound = BijectionIsoToGroupEquiv (bijIso f mono (onto mono bound))
