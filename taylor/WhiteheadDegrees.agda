{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadDegrees where

-- Contracting the attaching map using the two axes of a multiplication.
module AxesExtension where

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
  open import Cubical.Foundations.Path using (Square→compPath; compPathR→PathP∙∙)
  open import Cubical.Foundations.Pointed using (idfun∙)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Join using (join; inl; inr; push; join→)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; σS)
  open import Cubical.HITs.Susp using (suspFun; merid)
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr')
  open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)

  private
    mere : {r : ℕ} {X : Type₀} → isConnected (suc r) X → PT.∥ X ∥₁
    mere {r} c = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedSubtr' r 1 c))

  -- A binary operation supplies a square at each pair of loops. Its boundary
  -- interchanges the two axis loops, precisely the relation needed to contract
  -- the Whitehead attachment on their join.
  private module Axes {X Y : Type₀} (b : Y) (loop : X → b ≡ b) (h : Y → Y → Y) where
    c = h b b
    left right : X → c ≡ c
    left x = cong (λ z → h z b) (loop x)
    right y = cong (h b) (loop y)

    contract : (x y : X)
      → PathP (λ i → left x i ≡ right y (~ i)) (right y ∙ left x) refl
    contract x y = compPathR→PathP∙∙
      (Square→compPath (λ i j → h (loop x j) (loop y i))
      ∙ cong (left x ∙_) (lUnit (right y))
      ∙ sym (doubleCompPath≡compPath (left x) refl (right y)))

    attaching : join X X → Y
    attaching (inl x) = c
    attaching (inr y) = c
    attaching (push x y i) = (right y ∙ left x) i

    extension : attaching ≡ (λ _ → c)
    extension = funExt λ { (inl x) → left x
                         ; (inr y) → sym (right y)
                         ; (push x y j) i → contract x y i j }

  module On (r : ℕ) where
    m = suc r
    n = suc m
    S = S₊ n
    b = ptSn n
    pre = [_∣_]-pre {n = m} {m = m} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))

    private
      X = S₊ m
      a = ptSn m
      loop : X → b ≡ b
      loop = σS {n = m}

      natural : (f : X → X) → f a ≡ a → (x : X)
        → cong (suspFun f) (loop x) ≡ loop (f x) ∙ refl
      natural f point x = cong-∙ (suspFun f) (merid x) (sym (merid a))
        ∙ cong (λ z → merid (f x) ∙ sym (merid z)) point
        ∙ rUnit (loop (f x))

    null : (h : S → S → S) (f g : S₊ m → S₊ m)
      → (λ x → h x b) ≡ suspFun f → h b ≡ suspFun g
      → PT.∥ (λ z → fst pre (join→ f g z)) ≡ (λ _ → b) ∥₁
    null h f g p q = PT.rec3 PT.squash₁ (λ u v w → PT.∣ finish u v w ∣₁)
      (mere (isConnectedPath m (sphereConnected m) (f a) a))
      (mere (isConnectedPath m (sphereConnected m) (g a) a))
      (mere (isConnectedPath m (isConnectedPath n (sphereConnected n) (h b b) b) s t))
      where
      module A = Axes b loop h
      s t : h b b ≡ b
      s i = p i b
      t i = q i b

      finish : f a ≡ a → g a ≡ a → s ≡ t
        → (λ z → fst pre (join→ f g z)) ≡ (λ _ → b)
      finish u v w = sym compare ∙ A.extension ∙ cong (λ z _ → z) s
        where
        -- The axis homotopies move the basepoint along s and t. Simple
        -- connectivity lets us use the same path for both families.
        first : PathP (λ i → X → s i ≡ s i) A.left (λ x → loop (f x) ∙ refl)
        first = (λ i x → cong (p i) (loop x)) ▷ funExt (natural f u)

        second : PathP (λ i → X → s i ≡ s i) A.right (λ y → loop (g y) ∙ refl)
        second = subst (λ path → PathP (λ i → X → path i ≡ path i)
                             A.right (λ y → loop (g y) ∙ refl)) (sym w)
          ((λ i y → cong (q i) (loop y)) ▷ funExt (natural g v))

        compare : A.attaching ≡ (λ z → fst pre (join→ f g z))
        compare = funExt λ { (inl x) → s
                           ; (inr y) → s
                           ; (push x y j) i → (second i y ∙ first i x) j }


-- A binary operation of bidegree (a,b) annihilates the Whitehead square
-- after multiplication by ab.  The proof computes the degree of a join
-- and only uses the group action in the source of the attaching map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Int using (ℤ; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereToPropElim)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp; degree∥₂Iso)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; join→Sphere; sphere→Join)
open import Cubical.HITs.Join using (join; join→)
open import Cubical.HITs.Susp using (suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Whitehead using ([_∣_])
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
import JoinDegree as JD

-- Every self-map in dimension at least two is merely a suspension.
-- Choose a class one dimension lower by its degree, then eliminate
-- its set truncation only into the proposition asserting existence.
abstract
  desuspend : (r : ℕ) (u : S₊ (suc (suc r)) → S₊ (suc (suc r)))
    → PT.∥ Σ[ f ∈ (S₊ (suc r) → S₊ (suc r)) ] u ≡ suspFun f ∥₁
  desuspend r u = choose (Iso.inv D a) (Iso.sec D a)
    where
    D : Iso ST.∥ (S₊ (suc r) → S₊ (suc r)) ∥₂ ℤ
    D = degree∥₂Iso r
    a : ℤ
    a = degree (suc (suc r)) u
    choose : (v : ST.∥ (S₊ (suc r) → S₊ (suc r)) ∥₂) → Iso.fun D v ≡ a
      → PT.∥ Σ[ f ∈ (S₊ (suc r) → S₊ (suc r)) ] u ≡ suspFun f ∥₁
    choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) λ f p →
      PT.map (f ,_) (Iso.fun ST.PathIdTrunc₀Iso
        (isoFunInjective (degree∥₂Iso (suc r)) ST.∣ u ∣₂ ST.∣ suspFun f ∣₂
          (sym p ∙ degreeSusp (suc r) f)))

module Source (t : ℕ) where
  private
    D = S₊∙ (suc t)
    G = π'Gr t D
    unit = ST.∣ idfun∙ D ∣₂
    coord = fst (πₙ'Sⁿ≅ℤ t)
    read : GroupHom G ℤGroup
    read = Iso.fun coord , snd (πₙ'Sⁿ≅ℤ t)

    abstract
      multiple : (v : D →∙ D) → degree (suc t) (fst v) ℤ[ G ]· unit ≡ ST.∣ v ∣₂
      multiple v = isoFunInjective coord _ _
        (homPresℤ· read unit z ∙ cong (z ℤ[ ℤGroup ]·_) (πₙ'Sⁿ≅ℤ-idfun∙ t)
         ∙ rUnitℤ·ℤ z ∙ JD.pointed t v)
        where
        z : ℤ
        z = degree (suc t) (fst v)

  abstract
    kill : {A : Pointed₀} (w : D →∙ A) (v : S₊ (suc t) → S₊ (suc t))
      → fst w ∘ v ≡ (λ _ → pt A)
      → degree (suc t) v ℤ[ π'Gr t A ]· ST.∣ w ∣₂ ≡ GroupStr.1g (snd (π'Gr t A))
    kill {A} w v h = PT.rec (GroupStr.is-set (snd H) _ _) based
      (sphereToPropElim t {A = λ x → PT.∥ x ≡ pt D ∥₁}
        (λ _ → PT.squash₁) PT.∣ refl ∣₁ (v (pt D)))
      where
      H : Group₀
      H = π'Gr t A
      z : ℤ
      z = degree (suc t) v
      post : GroupHom G H
      post = π'∘∙Hom t w
      based : v (pt D) ≡ pt D → z ℤ[ π'Gr t A ]· ST.∣ w ∣₂ ≡ GroupStr.1g (snd (π'Gr t A))
      based p = cong (z ℤ[ H ]·_) (sym (cong ST.∣_∣₂ (∘∙-idˡ w)))
        ∙ sym (homPresℤ· post unit z) ∙ cong (fst post) (multiple (v , p))
        ∙ cong ST.∣_∣₂ (constantPointed≡ (w ∘∙ (v , p)) h)

module On (r : ℕ) where
  m = suc r
  n = suc m
  S = S₊ n
  b = ptSn n
  G = π'Gr (m + m) (S₊∙ n)
  square = [_∣_] {n = m} {m = m} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))
  Killed : ℤ → Type₀
  Killed z = z ℤ[ G ]· ST.∣ square ∣₂ ≡ GroupStr.1g (snd G)

  private
    X = S₊ m
    JX = join X X
    chart = IsoSphereJoin m m
    to = join→Sphere m m
    back = sphere→Join m m
    change : (X → X) → (X → X) → S₊ (suc (m + m)) → S₊ (suc (m + m))
    change f g = to ∘ join→ f g ∘ back

    abstract
      change-degree : (f g : X → X)
        → degree (suc (m + m)) (change f g) ≡ degree m f · degree m g
      change-degree f g =
        subst (λ d → (c : JX ≃ S₊ d) → JD.via c (join→ f g) ≡ degree m f · degree m g)
          (sym (cong (suc ∘ suc) (+-suc r r)))
          (λ c → JD.product r r (idEquiv X) (idEquiv X) c f g)
          (isoToEquiv chart)

      lifted : (h : S → S → S) (f g : X → X)
        → (λ x → h x b) ≡ suspFun f → h b ≡ suspFun g
        → Killed (degree n (λ x → h x b) · degree n (h b))
      lifted h f g l s = PT.rec (GroupStr.is-set (snd G) _ _) finish (AxesExtension.On.null r h f g l s)
        where
        factor : degree (suc (m + m)) (change f g) ≡ degree n (λ x → h x b) · degree n (h b)
        factor = change-degree f g ∙ cong₂ _·_
          (degreeSusp m f ∙ cong (degree n) (sym l)) (degreeSusp m g ∙ cong (degree n) (sym s))
        finish : Path (JX → S) (λ z → fst (AxesExtension.On.pre r) (join→ f g z)) (λ _ → b)
          → Killed (degree n (λ x → h x b) · degree n (h b))
        finish q = subst Killed factor (Source.kill (m + m) {A = S₊∙ n} square (change f g)
          (funExt λ x → cong (fst (AxesExtension.On.pre r)) (Iso.ret chart (join→ f g (back x)))
            ∙ funExt⁻ q (back x)))

  abstract
    annihilates : (h : S → S → S) → Killed (degree n (λ x → h x b) · degree n (h b))
    annihilates h = PT.rec2 (GroupStr.is-set (snd G) _ _)
      (λ { (f , l) (g , s) → lifted h f g l s })
      (desuspend r (λ x → h x b)) (desuspend r (h b))
