{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.RelatorCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C

Even : {ℓ : Level} (G : Group ℓ) → G .fst → Type ℓ
Even G x = PT.∥ Σ[ a ∈ G .fst ] GroupStr._·_ (G .snd) a a ≡ x ∥₁
even-one : {ℓ : Level} (G : Group ℓ) → Even G (GroupStr.1g (G .snd))
even-one G = PT.∣ GroupStr.1g (G .snd) , GroupStr.·IdL (G .snd) _ ∣₁
even-map : {ℓ ℓ' : Level} {G : Group ℓ} {H : Group ℓ'}
  (f : GroupHom G H) {x : G .fst} → Even G x → Even H (f .fst x)
even-map f = PT.map λ { (t , p) → f .fst t , sym (IsGroupHom.pres· (f .snd) t t) ∙ cong (f .fst) p }
even-diff : {ℓ ℓ' : Level} {G : Group ℓ} {H : Group ℓ'}
  (f : GroupHom G H) (a b : G .fst)
  → Even G (GroupStr._·_ (G .snd) a (GroupStr.inv (G .snd) b))
  → Even H (GroupStr._·_ (H .snd) (f .fst a) (GroupStr.inv (H .snd) (f .fst b)))
even-diff {H = H} f a b p = subst (Even H)
  (IsGroupHom.pres· (f .snd) a _
    ∙ cong (GroupStr._·_ (H .snd) (f .fst a)) (IsGroupHom.presinv (f .snd) b)) (even-map f p)
agree : {ℓ : Level} (G : Group ℓ) (a b : G .fst)
  → GroupStr._·_ (G .snd) a (GroupStr.inv (G .snd) b) ≡ GroupStr.1g (G .snd) → a ≡ b
agree G a b p = C.Operations.·CancelR G (GroupStr.inv (G .snd) b)
  (p ∙ sym (GroupStr.·InvR (G .snd) b))

record Residue {ℓG ℓD : Level} (G : Group ℓG) (D : Group ℓD) (ℓW : Level)
  : Type (ℓ-suc (ℓ-max ℓG (ℓ-max ℓD ℓW))) where
  private
    module G = GroupStr (G .snd)
    module D = GroupStr (D .snd)
  field
    witness : G .fst → D .fst → Type ℓW
    lifts : (g : G .fst) → PT.∥ Σ[ d ∈ D .fst ] witness g d ∥₁
    difference : {g h : G .fst} {d e : D .fst}
      → witness g d → witness h e → PT.∥ witness (G._·_ g (G.inv h)) (D._·_ d (D.inv e)) ∥₁
    detects : {g : G .fst} {d : D .fst} → witness g d → Even D d → g ≡ G.1g
open Residue public

module Detection {ℓG ℓD ℓW : Level} {G : Group ℓG} {D : Group ℓD} (R : Residue G D ℓW) where
  private
    module G = GroupStr (G .snd)
    module D = GroupStr (D .snd)
  detected : {g h : G .fst} {a b : D .fst} → witness R g a → witness R h b
    → Even D (D._·_ a (D.inv b)) → g ≡ h
  detected {g} {h} r s even = PT.rec (G.is-set g h)
    (λ w → agree G g h (detects R w even)) (difference R r s)
  equal-value : {g h : G .fst} {a : D .fst} → witness R g a → witness R h a → g ≡ h
  equal-value {a = a} r s = detected r s (subst (Even D) (sym (D.·InvR a)) (even-one D))
  generates : (f : D .fst → G .fst) (v undo : D .fst → D .fst)
    → ((d : D .fst) → v (undo d) ≡ d)
    → ((a : D .fst) → witness R (f a) (v a))
    → (g : G .fst) → PT.∥ fiber f g ∥₁
  generates f v undo sec cert g = PT.map
    (λ { (d , w) → undo d , equal-value
      (subst (witness R (f (undo d))) (sec d) (cert (undo d))) w }) (lifts R g)

module Components {ℓ : Level} (A : AbGroup ℓ) where
  AG = AbGroup→Group A
  AA = DirProd AG AG
  open C.Operations AG
  first second : GroupHom AA AG
  first = fst , makeIsGroupHom (λ _ _ → refl)
  second = snd , makeIsGroupHom (λ _ _ → refl)
  negative-second : GroupHom AA AG
  negative-second = invHom AA A second
  both-negative : GroupHom AA AG
  both-negative = compHom AA A (invHom AA A first) negative-second
  pair : GroupHom AA AG → GroupHom AA AG → GroupHom AA AA
  pair f g .fst x = f .fst x , g .fst x
  pair f g .snd = makeIsGroupHom λ x y → cong₂ _,_ (IsGroupHom.pres· (f .snd) x y) (IsGroupHom.pres· (g .snd) x y)
  mixed recover : GroupHom AA AA
  mixed = pair second both-negative
  recover = pair both-negative first
  recover-mixed : (q : AA .fst) → recover .fst (mixed .fst q) ≡ q
  recover-mixed (s , t) = ΣPathP
    (cong (inv t ·_) (invDistr (inv s) (inv t) ∙ cong₂ _·_ (invInv t) (invInv s)) ∙ cancel-head t s , refl)
  mixed-recover : (q : AA .fst) → mixed .fst (recover .fst q) ≡ q
  mixed-recover (e , d) = ΣPathP
    (refl , cong (_· inv e) (invDistr (inv e) (inv d) ∙ cong₂ _·_ (invInv d) (invInv e)) ∙ cancel-tail d e)

module Assembly {ℓA ℓL ℓT ℓU ℓWl ℓWt ℓWu : Level}
  (A : AbGroup ℓA) (L : Group ℓL) (T : Group ℓT) (U : Group ℓU)
  (Rl : Residue L (AbGroup→Group A) ℓWl)
  (Rt : Residue T (AbGroup→Group A) ℓWt)
  (Ru : Residue U (DirProd (AbGroup→Group A) (AbGroup→Group A)) ℓWu)
  (alpha : A .fst → L .fst) (beta : A .fst → T .fst)
  (u : (L .fst × T .fst) → U .fst)
  (al : (a : A .fst) → witness Rl (alpha a) a)
  (be : (b : A .fst) → witness Rt (beta b) (GroupStr.inv (AbGroup→Group A .snd) b))
  (ax : (s t : A .fst) → witness Ru (u (alpha s , beta t)) (Components.mixed A .fst (s , t)))
  (null-even : (d : A .fst × A .fst) → witness Ru (GroupStr.1g (U .snd)) d
    → Even (DirProd (AbGroup→Group A) (AbGroup→Group A)) d) where
  private
    module L = GroupStr (L .snd)
    module T = GroupStr (T .snd)
    module U = GroupStr (U .snd)
    module A = C.Operations (AbGroup→Group A)
    module Matrix = Components A
    module AA = GroupStr (Matrix.AA .snd)
    module Left = Detection Rl
    module Right = Detection Rt
    module Axis = Detection Ru
  left-generation : (x : L .fst) → PT.∥ fiber alpha x ∥₁
  left-generation = Left.generates alpha (λ a → a) (λ a → a) (λ _ → refl) al
  right-generation : (y : T .fst) → PT.∥ fiber beta y ∥₁
  right-generation = Right.generates beta A.inv A.inv A.invInv be
  axial-surjective : (z : U .fst) → PT.∥ fiber u z ∥₁
  axial-surjective z = PT.map
    (λ { (d , w) → (alpha (Matrix.recover .fst d .fst) , beta (Matrix.recover .fst d .snd)) ,
      Axis.equal-value (subst (witness Ru _) (Matrix.mixed-recover d)
        (ax (Matrix.recover .fst d .fst) (Matrix.recover .fst d .snd))) w }) (lifts Ru z)
  even-of-equal : {g h : U .fst} {d e : Matrix.AA .fst}
    → witness Ru g d → witness Ru h e → g ≡ h → Even Matrix.AA (AA._·_ d (AA.inv e))
  even-of-equal {g} {h} {d} {e} r s same = PT.rec PT.squash₁
    (λ w → null-even _ (subst (λ z → witness Ru z (AA._·_ d (AA.inv e)))
      (cong (λ z → U._·_ z (U.inv h)) same ∙ U.·InvR h) w)) (difference Ru r s)
  representatives-injective : (a c b d : A .fst)
    → u (alpha a , beta c) ≡ u (alpha b , beta d)
    → (alpha a , beta c) ≡ (alpha b , beta d)
  representatives-injective a c b d same = ΣPathP
    (Left.detected (al a) (al b) (even-diff Matrix.first (a , c) (b , d) back)
    , Right.detected (be c) (be d) (even-diff Matrix.negative-second (a , c) (b , d) back))
    where
    lifted : Even Matrix.AA
      (AA._·_ (Matrix.recover .fst (Matrix.mixed .fst (a , c)))
        (AA.inv (Matrix.recover .fst (Matrix.mixed .fst (b , d)))))
    lifted = even-diff Matrix.recover (Matrix.mixed .fst (a , c)) (Matrix.mixed .fst (b , d))
      (even-of-equal (ax a c) (ax b d) same)
    back : Even Matrix.AA (AA._·_ (a , c) (AA.inv (b , d)))
    back = subst (Even Matrix.AA)
      (cong₂ AA._·_ (Matrix.recover-mixed (a , c)) (cong AA.inv (Matrix.recover-mixed (b , d)))) lifted
  axial-injective : (p q : L .fst × T .fst) → u p ≡ u q → p ≡ q
  axial-injective p q same = PT.rec target
    (λ a → PT.rec target
      (λ c → PT.rec target
        (λ b → PT.rec target (finish a c b) (right-generation (q .snd)))
        (left-generation (q .fst)))
      (right-generation (p .snd)))
    (left-generation (p .fst))
    where
    target = isSet× L.is-set T.is-set p q
    finish : fiber alpha (p .fst) → fiber beta (p .snd)
      → fiber alpha (q .fst) → fiber beta (q .snd) → p ≡ q
    finish (a , ha) (c , hc) (b , hb) (d , hd) =
      sym (ΣPathP (ha , hc))
      ∙ representatives-injective a c b d
        (cong u (ΣPathP (ha , hc)) ∙ same ∙ sym (cong u (ΣPathP (hb , hd))))
      ∙ ΣPathP (hb , hd)
  axial-equivalence : isEquiv u
  axial-equivalence = isEmbedding×isSurjection→isEquiv
    (injEmbedding U.is-set (λ {p} {q} → axial-injective p q) , axial-surjective)
