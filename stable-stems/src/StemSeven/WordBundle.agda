{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.WordBundle where

private
  module ConePushProd where
    -- Attaching two cones by pushout product attaches a single cone
    -- on the join of their boundaries.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; iso)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Unit using (tt; Unit)
    open import Cubical.HITs.Pushout
    open import Cubical.HITs.Pushout.PushoutProduct using (PushProd; _×̂_)
    import Cubical.HITs.Join.Base as J
    open import StemSeven.ProductPaste

    private
      variable
        D E A X B Y : Type₀
        f : A → X
        g : B → Y

    term : (D : Type₀) → D → Unit
    term D _ = tt

    Cell : {A X : Type₀} → Type₀ → (A → X) → Type₀
    Cell {A} {X} D f = Σ[ w ∈ (D → A) ] Σ[ e ∈ (cofib w ≃ X) ] ((z : A) → fst e (inr z) ≡ f z)

    to-cell : Change (term D) f → Cell D f
    to-cell {D = D} {f = f} (change l r c p) =
      l , compEquiv (symPushout (term D) l) (Pushout→commSquare (SquareFor (term D) f l r c) , p) ,
        λ _ → refl

    from-cell : Cell D f → Change (term D) f
    from-cell {D = D} {f = f} (w , e , p) =
      paste (standard w (term D))
        (along _ f (idEquiv _) (compEquiv (symPushout w (term D)) e) (λ z → sym (p z)))

    rename : D ≃ E → Change (term D) (term E)
    rename {D = D} {E = E} e = along (term D) (term E) e (idEquiv _) (λ _ → refl)

    private
      module Exchange {A X B Y : Type₀} (f : A → X) (g : B → Y) where
        swap : {A B : Type₀} → A × B → B × A
        swap (x , y) = y , x
        switch : PushProd f g → PushProd g f
        switch (inl z) = inr (swap z)
        switch (inr z) = inl (swap z)
        switch (push z i) = push (swap z) (~ i)
        back : PushProd g f → PushProd f g
        back (inl z) = inr (swap z)
        back (inr z) = inl (swap z)
        back (push z i) = push (swap z) (~ i)
        section : (x : PushProd g f) → switch (back x) ≡ x
        section (inl z) = refl
        section (inr z) = refl
        section (push z i) = refl
        retract : (x : PushProd f g) → back (switch x) ≡ x
        retract (inl z) = refl
        retract (inr z) = refl
        retract (push z i) = refl
        square : (x : PushProd f g) → (g ×̂ f) (switch x) ≡ swap ((f ×̂ g) x)
        square (inl z) = refl
        square (inr z) = refl
        square (push z i) = refl

        result : Change (f ×̂ g) (g ×̂ f)
        result = along _ _ (isoToEquiv (iso switch back section retract))
          (isoToEquiv (iso swap swap (λ _ → refl) (λ _ → refl))) square

      module Start (D E : Type₀) where
        T = PushProd (term D) (term E)
        M = J.join D E
        code : Iso M T
        Iso.fun code (J.inl x) = inl (x , tt)
        Iso.fun code (J.inr y) = inr (tt , y)
        Iso.fun code (J.push x y i) = push (x , y) i
        Iso.inv code (inr (_ , y)) = J.inr y
        Iso.inv code (inl (x , _)) = J.inl x
        Iso.inv code (push (x , y) i) = J.push x y i
        Iso.sec code (inl _) = refl
        Iso.sec code (inr _) = refl
        Iso.sec code (push _ i) = refl
        Iso.ret code (J.inl _) = refl
        Iso.ret code (J.inr _) = refl
        Iso.ret code (J.push _ _ i) = refl

        test : (z : M) → (term D ×̂ term E) (Iso.fun code z) ≡ (tt , tt)
        test (J.inl _) = refl
        test (J.inr _) = refl
        test (J.push _ _ i) = refl

        result : Change (term M) (term D ×̂ term E)
        result = along _ _ (isoToEquiv code)
          (isoToEquiv (iso (λ _ → tt , tt) (λ _ → tt) (λ _ → refl) (λ _ → refl))) test

    abstract
      pair : Change (term D) f → Change (term E) g → Change (term (J.join D E)) (f ×̂ g)
      pair {D = D} {f = f} {E = E} {g = g} s t =
        paste (Start.result D E) (paste (product s (term E))
          (paste (Exchange.result f (term E)) (paste (product t f) (Exchange.result g f))))

private
  module WordCell where
    -- A cell in every positive even dimension in the James filtration
    -- of the two-sphere. The equivalence is relative to the lower stage.
    open import Cubical.Foundations.Prelude hiding (J)
    open import Cubical.Foundations.Pointed using (pt)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; _+_; suc; +-suc)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
    import Cubical.HITs.James.Inductive.Base as I
    import Cubical.HITs.James.Inductive.PushoutFormula as W
    open import Cubical.HITs.Pushout
    open import Cubical.HITs.Pushout.PushoutProduct using (PushProd; _×̂_)
    open import StemSeven.ProductPaste
    open ConePushProd

    private
      X = S₊∙ 2
    J : ℕ → Type₀
    J = I.𝕁ames X

    private
      add : (n : ℕ) → J n → J (suc n)
      add n = I.incl
      pole : Unit → S₊ 2
      pole _ = pt X
      abstract
        point : Change (term (S₊ 1)) pole
        point = paste (standard (term (S₊ 1)) (term (S₊ 1)))
          (along inl pole (idEquiv _) PushoutSusp≃Susp (λ _ → refl))

        start : Change (term (S₊ 1)) (add 0)
        start = paste point
          (along pole (add 0) (invEquiv (W.𝕁ames0≃ X)) (W.≃𝕁ames1 X) (λ _ → I.unit I.[]))

      rim : ℕ → Type₀
      rim = W.𝕁amesPush X
      base : (n : ℕ) → PushProd pole (add n) ≃ rim n
      base n = invEquiv (W.𝕁amesPush≃ X n)
      same : (n : ℕ) (z : PushProd pole (add n)) → W.leftMap X (fst (base n) z) ≡ (pole ×̂ add n) z
      same n (inl (tt , b)) = refl
      same n (inr a) = refl
      same n (push (tt , a) i) = refl

      abstract
        stage-push : (n : ℕ) → Change (pole ×̂ add n) (add (suc n))
        stage-push n = paste (along _ (W.leftMap X) (base n) (idEquiv _) (same n))
          (paste (standard (W.rightMap X) (W.leftMap X))
            (along inl (add (suc n)) (idEquiv _)
              (compEquiv (symPushout _ _) (W.≃𝕁ames2+n X n)) (λ z → refl)))

        stages : (n : ℕ) → Change (term (S₊ (suc (n + n)))) (add n)
        stages 0 = start
        stages (suc n) = subst (λ k → Change (term (S₊ (suc (suc k)))) (add (suc n)))
          (sym (+-suc n n)) (paste (rename (invEquiv (isoToEquiv (IsoSphereJoin 1 (suc (n + n))))))
            (paste (pair point (stages n)) (stage-push n)))

    abstract
      word : (n : ℕ) → Σ[ w ∈ (S₊ (suc (n + n)) → J n) ]
        Σ[ e ∈ (cofib w ≃ J (suc n)) ] ((z : J n) → fst e (inr z) ≡ I.incl z)
      word n = to-cell (stages n)

private
  module BundleConnected where
    -- The total-space map of a pullback has the connectivity of the base map.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedRetract)
    open import StemSeven.BundleStep using (total-map)

    module _ {X Y : Type₀} (i : X → Y) (F : Y → Type₀) where
      private
        B = Σ X (F ∘ i)
        R = Σ Y F
        f = total-map i F

        lift-at : (x : X) (y : Y) → i x ≡ y → Type₀
        lift-at x y _ = (v : F y) → fiber f (y , v)

        lift-path : (x : X) {y : Y} → (p : i x ≡ y) → lift-at x y p
        lift-path x = J (lift-at x) (λ v → (x , v) , refl)

        triangle : (b : B) {r : R} (p : f b ≡ r) →
          lift-path (fst b) (cong fst p) (snd r) ≡ (b , p)
        triangle (x , v) = J
          (λ r p → lift-path x (cong fst p) (snd r) ≡ ((x , v) , p))
          (cong (λ h → h v) (JRefl (lift-at x) (λ u → (x , u) , refl)))

      abstract
        total-connected : (n : ℕ) → isConnectedFun n i → isConnectedFun n f
        total-connected n c (y , v) = isConnectedRetract n
          (λ { (b , p) → fst b , cong fst p })
          (λ { (x , p) → lift-path x p v })
          (λ { (b , p) → triangle b p }) (c y)

-- Pull the principal circle bundle back to every finite James stage.
-- A chart at the cone tip is needed only up to mere existence.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (pt; typ)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.James.Inductive.PushoutFormula as W
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; circle; module CP; line; total)
open import StemSeven.ProjectiveApproximation using (on-unit)
open import StemSeven.MooreJamesCell using (b; R; module Read; module J₂)
open WordCell using (J; word)
open import StemSeven.BundleStep using (total-map; step)
open BundleConnected using (total-connected)
open import StemSeven.TwoCells using (Two)

private
  module Stage = J₂.Stage
  F : L → Type₀
  F x = pt BT ≡ b x

  toL : (n : ℕ) → J n → L
  toL n = fst Read.∞≃Ω ∘ Stage.inl∞ 2 (sphereConnected 2) n

  restrict : (n : ℕ) (x : J n) → toL (suc n) (I.incl x) ≡ toL n x
  restrict n x = cong (fst Read.∞≃Ω) (sym (Colim.push x))

  abstract
    local-chart : (x : L) → PT.∥ F x ≃ S₊ 1 ∥₁
    local-chart x = Tr.rec PT.squash₁
      (λ p → PT.∣ compEquiv (compPathrEquiv p) circle ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
        (b x) (pt BT)))

    letter : (z : S₊ 2) → toL 1 (z I.∷ I.[]) ≡ toSusp (S₊∙ 2) z
    letter z = sym (restrict 1 x)
      ∙ sym (cong (toL 2) (cong (invEq Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst J₂.M≃J₂push)
          (retEq J₂.M≃C (P.inr z)) ∙ retEq Stage.𝕁₂≃P[X×X←X⋁X→X] (I.incl x)))
      ∙ Read.bottom-is-suspension-unit z
      where
      x : J 1
      x = z I.∷ I.[]

Rstage : ℕ → Type₀
Rstage n = Σ (J n) (F ∘ toL n)

read : Rstage 5 → R
read = total-map (toL 5) F

abstract
  connected : isConnectedFun 12 read
  connected = total-connected (toL 5) F 12 (isConnectedComp _ _ _
    (isEquiv→isConnected _ (snd Read.∞≃Ω) _) (Stage.isConnectedInl 2 (sphereConnected 2) 5))

  bottom : S₊ 3 ≃ Rstage 1
  bottom = compEquiv (invEquiv (compEquiv
    (Σ-cong-equiv-snd (λ z → compPathrEquiv (cong b (letter z) ∙ on-unit z)))
    (compEquiv (Σ-cong-equiv-fst {B = CP.principal 1} (invEquiv line)) (total 1))))
    (Σ-cong-equiv-fst {B = F ∘ toL 1} (W.≃𝕁ames1 (S₊∙ 2)))

  bundle : (n : ℕ) → PT.∥ Two (n + n) (Rstage n) (Rstage (suc n)) ∥₁
  bundle n = subst (λ j → PT.∥ Two (n + n) (Σ (J n) (F ∘ j)) (Rstage (suc n)) ∥₁)
    (funExt (restrict n)) (PT.map
      (λ ch → let u , v , a , _ , c = step (n + n) w e I.incl h (F ∘ toL (suc n)) ch
              in u , v , a , c)
      (local-chart (toL (suc n) (fst e (P.inl tt)))))
    where
    w : S₊ (suc (n + n)) → J n
    w = fst (word n)
    e : P.cofib w ≃ J (suc n)
    e = fst (snd (word n))
    h : (x : J n) → fst e (P.inr x) ≡ I.incl x
    h = snd (snd (word n))
