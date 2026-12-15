{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SplitKernel where

-- An order-two kernel and two involutive lifts split the inverse
-- image of a marked Klein four-group. This argument needs no
-- finiteness hypothesis on the ambient group.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; idIso)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (prodIso; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; surjection-bound; isPropBound)
open import StemThree.BoundExhaustion using (exhausts)

C₂ = ℤGroup/ 2
Klein = DirProd C₂ C₂
Cube = DirProd C₂ Klein

private
  module C = GroupStr (snd C₂)
  module K = GroupStr (snd Klein)
  open IsGroupHom

e₁ e₂ : fst Klein
e₁ = (1 , tt) , C.1g
e₂ = C.1g , (1 , tt)

a₁ a₂ a₃ : fst Cube
a₁ = (1 , tt) , K.1g
a₂ = C.1g , e₁
a₃ = C.1g , e₂

-- Bound controls arbitrary finite families. Apply it to the eight
-- marked elements and one further element via BoundExhaustion.
code : Iso (fst Cube) (Fin 8)
code = compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2}))
  (Iso-Fin×Fin-Fin· {2} {4})

private
  cube-bound : Bound 8 (fst Cube)
  cube-bound _ f = PT.∣ Iso.fun code ∘ f , (λ i j p → sym (Iso.ret code (f i))
    ∙ cong (Iso.inv code) p ∙ Iso.ret code (f j)) ∣₁

  module Cyclic (G : Group₀) (x : fst G)
    (xx : GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)) where
    open GroupStr (snd G)

    read : fst C₂ → fst G
    read (zero , _) = 1g
    read (suc _ , _) = x

    send : GroupHom C₂ G
    fst send = read
    snd send = makeIsGroupHom λ
      { (zero , _) b → cong read (C.·IdL b) ∙ sym (·IdL (read b))
      ; a (zero , _) → cong read (C.·IdR a) ∙ sym (·IdR (read a))
      ; (1 , _) (1 , _) → sym xx
      ; (suc (suc _) , p) _ → Empty.rec p
      ; _ (suc (suc _) , p) → Empty.rec p }

module On (G H : Group₀)
  (comm : (a b : fst G) → GroupStr._·_ (snd G) a b ≡ GroupStr._·_ (snd G) b a)
  (p : GroupHom G H) (onto : isSurjective p)
  (w : fst G) (nw : ¬ (w ≡ GroupStr.1g (snd G)))
  (ww : GroupStr._·_ (snd G) w w ≡ GroupStr.1g (snd G)) (pw : isInKer p w)
  (kernel : (z : fst G) → isInKer p z → (z ≡ GroupStr.1g (snd G)) ⊎ (z ≡ w))
  (x y : fst G) (xx : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (yy : pos 2 ℤ[ G ]· y ≡ GroupStr.1g (snd G))
  (h : GroupHom Klein H) (mono : isMono h)
  (px : fst p x ≡ fst h e₁) (py : fst p y ≡ fst h e₂) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    open A
    module W = Cyclic G w ww
    module X = Cyclic G x (cong (x ·_) (sym (·IdR x)) ∙ xx)
    module Y = Cyclic G y (cong (y ·_) (sym (·IdR y)) ∙ yy)

    interchange : (a b c d : fst G) → (a · c) · (b · d) ≡ (a · b) · (c · d)
    interchange a b c d = sym (·Assoc a c (b · d))
      ∙ cong (a ·_) (·Assoc c b d ∙ cong (_· d) (comm c b) ∙ sym (·Assoc b c d))
      ∙ ·Assoc a b (c · d)

    combine : {U V : Group₀} → GroupHom U G → GroupHom V G → GroupHom (DirProd U V) G
    fst (combine f g) (a , b) = fst f a · fst g b
    snd (combine f g) = makeIsGroupHom λ { (a , b) (c , d) →
      cong₂ _·_ (pres· (snd f) a c) (pres· (snd g) b d)
      ∙ interchange (fst f a) (fst g b) (fst f c) (fst g d) }

    pair = combine X.send Y.send

  hom : GroupHom Cube G
  hom = combine W.send pair

  abstract
    first : fst hom a₁ ≡ w
    first = cong (w ·_) (pres1 (snd pair)) ∙ ·IdR w

    second : fst hom a₂ ≡ x
    second = ·IdL _ ∙ ·IdR x

    third : fst hom a₃ ≡ y
    third = ·IdL _ ∙ ·IdL y

    projection : (v : fst Cube) → fst p (fst hom v) ≡ fst h (snd v)
    projection (a , b , c) = pres· (snd p) (fst W.send a) (fst pair (b , c))
      ∙ cong₂ B._·_ (kill a) (pres· (snd p) (fst X.send b) (fst Y.send c)
        ∙ cong₂ B._·_ (left b) (right c)
        ∙ sym (pres· (snd h) (b , C.1g) (C.1g , c))
        ∙ cong (fst h) (≡-× (C.·IdR b) (C.·IdL c))) ∙ B.·IdL _
      where
      kill : (a : fst C₂) → isInKer p (fst W.send a)
      kill = ℤ/2-elim {A = λ i → isInKer p (fst W.send i)} (pres1 (snd p)) pw
      left : (b : fst C₂) → fst p (fst X.send b) ≡ fst h (b , C.1g)
      left = ℤ/2-elim {A = λ i → fst p (fst X.send i) ≡ fst h (i , C.1g)}
        (pres1 (snd p) ∙ sym (pres1 (snd h))) px
      right : (c : fst C₂) → fst p (fst Y.send c) ≡ fst h (C.1g , c)
      right = ℤ/2-elim {A = λ i → fst p (fst Y.send i) ≡ fst h (C.1g , i)}
        (pres1 (snd p) ∙ sym (pres1 (snd h))) py

    injective : isMono hom
    injective {a , u} {b , v} e = ≡-×
      (isInjective→isMono W.send faithful {a} {b}
        (GroupTheory.·CancelR G (fst pair u) (e ∙ cong (fst W.send b ·_) (cong (fst pair) (sym same)))))
      same
      where
      faithful : isInjective W.send
      faithful = ℤ/2-elim {A = λ i → isInKer W.send i → i ≡ C.1g}
        (λ _ → refl) (λ q → Empty.rec (nw q))
      same : u ≡ v
      same = mono {u} {v} (sym (projection (a , u)) ∙ cong (fst p) e ∙ projection (b , v))

    -- Every point above the marked subgroup has a unique first
    -- coordinate. The kernel alternatives compute it directly.
    lift-point : (g : fst G) (v : fst Klein) → fst p g ≡ fst h v →
      Σ[ a ∈ fst C₂ ] fst hom (a , v) ≡ g
    lift-point g v e = choose (kernel difference null)
      where
      difference : fst G
      difference = g · inv (fst pair v)
      agrees : fst p (fst pair v) ≡ fst h v
      agrees = cong (fst p) (sym (·IdL (fst pair v))) ∙ projection (C.1g , v)
      null : isInKer p difference
      null = pres· (snd p) g (inv (fst pair v))
        ∙ cong (fst p g B.·_) (presinv (snd p) (fst pair v)
          ∙ cong B.inv (agrees ∙ sym e)) ∙ B.·InvR _
      recover : difference · fst pair v ≡ g
      recover = sym (·Assoc g (inv (fst pair v)) (fst pair v))
        ∙ cong (g ·_) (·InvL _) ∙ ·IdR g
      choose : (difference ≡ 1g) ⊎ (difference ≡ w) →
        Σ[ a ∈ fst C₂ ] fst hom (a , v) ≡ g
      choose (inl d) = C.1g , cong (_· fst pair v) (sym d) ∙ recover
      choose (inr d) = (1 , tt) , cong (_· fst pair v) (sym d) ∙ recover

    unstable : Bound 8 (fst G) → isEquiv (fst hom)
    unstable small = isEmbedding×isSurjection→isEquiv
      (injEmbedding is-set injective , exhaustive)
      where
      exhaustive : isSurjective hom
      exhaustive g = PT.map (λ { (i , e) → Iso.inv code i , e })
        (exhausts small (fst hom ∘ Iso.inv code) cancel g)
        where
        cancel : {i j : Fin 8} → fst hom (Iso.inv code i) ≡ fst hom (Iso.inv code j) → i ≡ j
        cancel {i} {j} e = sym (Iso.sec code i)
          ∙ cong (Iso.fun code) (injective {Iso.inv code i} {Iso.inv code j} e)
          ∙ Iso.sec code j

    complete : Bound 8 (fst G) → isEquiv (fst h)
    complete small = isEmbedding×isSurjection→isEquiv
      (injEmbedding B.is-set mono , cover)
      where
      cover : isSurjective h
      cover z = PT.rec PT.squash₁ (λ { (g , e) → PT.map
        (λ { (v , t) → snd v , sym (projection v) ∙ cong (fst p) t ∙ e })
        (isEquiv→isSurjection (unstable small) g) }) (onto z)

    necessary : isEquiv (fst h) → Bound 8 (fst G)
    necessary e = surjection-bound (fst hom) cover cube-bound
      where
      cover : isSurjective hom
      cover g = PT.map (λ { (v , q) → let a , r = lift-point g v (sym q)
                                    in (a , v) , r }) (isEquiv→isSurjection e (fst p g))

  criterion : isEquiv (fst h) ≃ Bound 8 (fst G)
  criterion = propBiimpl→Equiv (isPropIsEquiv _) (isPropBound _ _) necessary complete
