{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesSphericalPair where

-- A refinement of the mixed cup: use a twice looped sphere
-- so that the third stem of the relative quotient is still visible.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (+-comm)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (north; south; merid; toSusp; toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesReading as J
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesBottomSmash as Smash
open import StemSeven.JamesBottomConnectivity using (bottom-connected)
open import StemSeven.JamesDimension using (dim-stage₂)

X = S₊∙ 11
Y = Ω (S₊∙ 13)
Z = Ω Y

unit : X →∙ Z
unit = Ω→ (toSuspPointed (S₊∙ 12)) ∘∙ toSuspPointed X

Quiet : (B.C →∙ Z) → Type₀
Quiet l = (p : typ (Ω (S₊∙ 8))) → fst l (P.inr (P.inr north , p)) ≡ refl

private
  module A = Smash.Axes (S₊∙ 4) (S₊∙ 7)
  module Word = J.J₂.LoopComparison 4 (sphereConnected 4)
    (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))
  e : A.Double ≃ S₊ 11
  e = compEquiv A.double≃smash (isoToEquiv (SphereSmashIso 4 7))

  cy : isConnected 13 (typ Y)
  cy = isConnectedPath 13 (sphereConnected 13) _ _
  cz : isConnected 12 (typ Z)
  cz = isConnectedPath 12 cy _ _
  cc : isConnected 12 (typ B.C)
  cc = isConnectedCofib 10 bottom-connected

  abstract
    pair : S₊ 4 → S₊ 7 → typ Z
    pair x y = fst unit (fst e (P.inr (P.inr (x , y))))

    paired : (x : S₊ 4) (y : S₊ 7) → pair x y ≡ fst unit (fst e (P.inr (P.inr (x , y))))
    paired x y = refl

  row : S₊ 4 → S₊ 8 → typ Y
  row x north = refl
  row x south = refl
  row x (merid y i) = pair x y i

  column : S₊ 8 → S₊ 5 → S₊ 13
  column t north = north
  column t south = north
  column t (merid x i) = row x t i

  mixed : typ J.stage → S₊ 8 → typ Y
  mixed x t = cong (column t) (fst J.read-word x) ∙ row north t

  abstract
    linear : (x : S₊ 4) (t : S₊ 8) → mixed (P.inr x) t ≡ row x t
    linear x t = cong (λ p → cong (column t) p ∙ row north t) (Word.bottom-is-suspension-unit x)
      ∙ cong (_∙ row north t) (cong-∙ (column t) (merid x) (sym (merid north)))
      ∙ compPathr-cancel (row north t) (row x t)

  Trivial = (x : typ J.stage) → mixed x (fst J.collapse x) ≡ refl
  Norm = (x : typ J.stage) → mixed x north ≡ refl

  abstract
    trivial : T.∥ Trivial ∥₁
    trivial = Dim.along-equiv (Cubical.Foundations.Equiv.invEquiv J.J₂.C≃J₂) dim-stage₂
      (λ x → mixed x (fst J.collapse x) ≡ refl)
      (λ x → isConnectedSubtr 9 3 (isConnectedPath 12 cy _ _))

    norm : T.∥ Norm ∥₁
    norm = Dim.along-equiv (Cubical.Foundations.Equiv.invEquiv J.J₂.C≃J₂) dim-stage₂
      (λ x → mixed x north ≡ refl)
      (λ x → isConnectedSubtr 9 3 (isConnectedPath 12 cy _ _))

  module With (p : Trivial) (q : Norm) where
    raw : typ J.Q.fib → typ Z
    raw (x , a) = sym (p x) ∙ cong (mixed x) a ∙ q x

    Fill = (x : S₊ 4) → refl ≡ raw (fst J.bottom x)

    choose : T.∥ Fill ∥₁
    choose = Dim.sphere 4 (λ x → refl ≡ raw (fst J.bottom x))
      (λ x → isConnectedSubtr 5 6 (isConnectedPath 11 cz _ _))

    out : Fill → B.C →∙ Z
    fst (out h) (P.inl tt) = refl
    fst (out h) (P.inr z) = raw z
    fst (out h) (P.push x i) = h x i
    snd (out h) = refl

    letters : (x : S₊ 4) → mixed (P.inr x) ≡ row x
    letters x = funExt (linear x)

    Line : (f : (x : S₊ 4) → mixed (P.inr x) north ≡ refl) → Type₀
    Line f = (x : S₊ 4) → f x ≡ cong (λ g → g north) (letters x)

    align : (f : (x : S₊ 4) → mixed (P.inr x) north ≡ refl) → T.∥ Line f ∥₁
    align f = Dim.sphere 4 (λ x → f x ≡ cong (λ g → g north) (letters x))
      (λ x → isConnectedSubtr 5 6 (isConnectedPath 11 (isConnectedPath 12 cy _ _) _ _))

    Origin = (x : S₊ 4) → pair x north ≡ refl
    origin : T.∥ Origin ∥₁
    origin = Dim.sphere 4 (λ x → pair x north ≡ refl)
      (λ x → isConnectedSubtr 5 6 (isConnectedPath 11 cz _ _))

    product : S₊ 4 → S₊ 7 → typ J.Q.fib
    product x y = P.inr x , toSusp (S₊∙ 7) y

    abstract
      shift : (s t : S₊ 8 → typ Y) (e : s ≡ t) (u : pt (S₊∙ 8) ≡ pt (S₊∙ 8)) →
        sym (cong (λ f → f north) e) ∙ cong s u ∙ cong (λ f → f north) e ≡ cong t u
      shift s t e u = J (λ t j →
        sym (cong (λ f → f north) j) ∙ cong s u ∙ cong (λ f → f north) j ≡ cong t u)
        (sym (lUnit _) ∙ sym (rUnit _)) e

      evaluates : Line (p ∘ P.inr) → Line (q ∘ P.inr) → Origin →
        (x : S₊ 4) (y : S₊ 7) → raw (product x y) ≡ pair x y
      evaluates a b c x y =
        cong₂ (λ u (v : _ ≡ (refl {x = pt (S₊∙ 13)})) → sym u ∙ cong (mixed (P.inr x)) (toSusp (S₊∙ 7) y) ∙ v) (a x) (b x)
        ∙ shift (mixed (P.inr x)) (row x) (letters x) (toSusp (S₊∙ 7) y)
        ∙ cong-∙ (row x) (merid y) (sym (merid north))
        ∙ cong (λ z → pair x y ∙ sym z) (c x) ∙ sym (rUnit (pair x y))

    abstract
      quiet : (h : Fill) → T.∥ Quiet (out h) ∥₁
      quiet h = T.map (λ path p →
        cong (λ z → sym (p₀) ∙ z ∙ q₀) (loops (mixed (P.inr north)) (funExt path) p)
          ∙ sym (h north))
        (Dim.sphere 8 (λ v → mixed (P.inr north) v ≡ refl)
          (λ v → isConnectedSubtr 9 3 (isConnectedPath 12 cy _ _)))
        where
        p₀ : mixed (P.inr north) north ≡ refl
        p₀ = p (P.inr north)
        q₀ : mixed (P.inr north) north ≡ refl
        q₀ = q (P.inr north)
        loops : (f : S₊ 8 → typ Y) → f ≡ (λ _ → refl) → (u : typ (Ω (S₊∙ 8))) →
          cong f u ≡ refl
        loops f t u = J (λ f t → cong f u ≡ refl) refl (sym t)

  -- A product comparison determines a map out of the smash here,
  -- since choices of homotopy on either axis are contractible in range.
  v : S₊ 4 × S₊ 7 → typ B.C
  v (x , y) = P.inr (P.inr x , toSusp (S₊∙ 7) y)
  first : (x : S₊ 4) → pt B.C ≡ v (x , north)
  first x = P.push x ∙ cong (λ z → fst B.quote-bottom (P.inr x , z))
    (sym (snd (toSuspPointed (S₊∙ 7))))

  middle : P.cofib A.bottom → typ B.C
  middle (P.inl tt) = pt B.C
  middle (P.inr p) = v p
  middle (P.push x i) = first x i

  Other = (y : S₊ 7) → pt B.C ≡ v (north , y)
  other : T.∥ Other ∥₁
  other = Dim.sphere 7 (λ y → pt B.C ≡ v (north , y))
    (λ y → isConnectedSubtr 8 3 (isConnectedPath 11 cc _ _))

  both : Other → A.Double → typ B.C
  both w (P.inl tt) = pt B.C
  both w (P.inr x) = middle x
  both w (P.push y i) = w y i

  axis : Other → X →∙ B.C
  fst (axis w) = both w ∘ invEq e
  snd (axis w) = cong (both w) (cong (invEq e)
    (sym (snd (Cubical.HITs.Sn.Multiplication.⋀S∙ 4 7))) ∙ retEq e (P.inl tt))

  -- Homotopies on either axis extend by the dimension of that axis.
  abstract
    descend : {U V : Type₀} (f : U → V) (dim : Dim.Dimension ℓ-zero 9 U)
      (g h : P.cofib f → typ Z) → ((x : V) → g (P.inr x) ≡ h (P.inr x)) →
      T.∥ ((x : P.cofib f) → g x ≡ h x) ∥₁
    descend f dim g h p = T.rec T.squash₁ (λ a → T.map
      (λ v → λ { (P.inl tt) → a ; (P.inr x) → p x ; (P.push u i) → v u i })
      (dim (λ u → PathP (λ i → g (P.push u i) ≡ h (P.push u i)) a (p (f u)))
        (λ u → isConnectedPathP 10 {A = λ i → g (P.push u i) ≡ h (P.push u i)} (isConnectedPath 11 cz _ _) _ _)))
      (Dim.inhabited (isConnectedSubtr 1 10 (isConnectedPath 11 cz _ _)))

  dim4 : Dim.Dimension ℓ-zero 9 (S₊ 4)
  dim4 = Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.sphere 4)))))
  dim7 : Dim.Dimension ℓ-zero 9 (S₊ 7)
  dim7 = Dim.weaken (Dim.weaken (Dim.sphere 7))

  module Compare (p : Trivial) (q : Norm) (h : With.Fill p q) (w : Other) where
    open With p q
    l = out h
    k = fst unit ∘ fst e

    abstract
      square : T.∥ (l ∘∙ axis w ≡ unit) ∥₁
      square = T.rec2 T.squash₁ (λ a b → T.rec T.squash₁ (λ c →
        T.rec T.squash₁ (λ row → T.map
          (λ both-path → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
            both-path (invEq e x) ∙ cong (fst unit) (secEq e x)))
          (descend A.vertical dim7 (fst l ∘ both w) k row))
          (descend A.bottom dim4 (fst l ∘ middle) (k ∘ P.inr)
            λ { (x , y) → evaluates a b c x y ∙ paired x y })) origin)
        (align (p ∘ P.inr)) (align (q ∘ P.inr))

Split = Σ[ v ∈ X →∙ B.C ] Σ[ l ∈ B.C →∙ Z ] (l ∘∙ v ≡ unit) × Quiet l

abstract
  split : T.∥ Split ∥₁
  split = T.rec2 T.squash₁ (λ p q → T.rec2 T.squash₁ (λ h w → T.map2
    (λ r t → axis w , With.out p q h , r , t)
      (Compare.square p q h w) (With.quiet p q h)) (With.choose p q) other) trivial norm
