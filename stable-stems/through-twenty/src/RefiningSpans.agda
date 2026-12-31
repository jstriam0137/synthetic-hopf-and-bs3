{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RefiningSpans where

-- Each kernel element may be killed by passage to a later frame.
-- This allows a quotient step as well as an endomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T

private module FiberRefinement where
  -- Finite approximation of maps into a loop space. The hypotheses
  -- express surjectivity and kernel death on individual iterated loops.

  private module FiniteRefinement where
    -- An elementwise vanishing criterion for a system of pointed spaces.
    -- Only finite composites of permitted transitions are used. No
    -- colimit of the system, filteredness or choice of a basis is needed.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath)
    open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
    open import Cubical.Data.Unit using (tt)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Loopspace using (Ω→; Ω^_; Ω^→; Ω^→∘∙)
    open import Cubical.Homotopy.Connected using (module elim)
    open import FiniteApproximations

    private
      module Edge {X Y : Pointed₀} (f : X →∙ Y) {x y : typ X}
        (p : x ≡ pt X) (r : x ≡ y) (q : y ≡ pt X) where

        loop = sym p ∙∙ r ∙∙ q
        a = cong (fst f) p ∙ snd f
        b = cong (fst f) q ∙ snd f
        l = fst (Ω→ f) loop

        panel : PathP (λ i → fst f (r i) ≡ l i) a b
        panel i t = hcomp (λ j → λ
          { (t = i0) → fst f (r i)
          ; (t = i1) → doubleCompPath-filler (sym (snd f)) (cong (fst f) loop) (snd f) j i
          ; (i = i0) → compPath-filler (cong (fst f) p) (snd f) j t
          ; (i = i1) → compPath-filler (cong (fst f) q) (snd f) j t })
          (fst f (doubleCompPath-filler (sym p) r q t i))

        close : l ≡ refl → PathP (λ i → fst f (r i) ≡ pt Y) a b
        close e = subst (λ u → PathP (λ i → fst f (r i) ≡ u i) a b) e panel

      loop-level : (n k : ℕ) (X : Pointed₀) → isOfHLevel n (typ X) → isOfHLevel n (typ ((Ω^ k) X))
      loop-level n zero X h = h
      loop-level n (suc k) X h = isOfHLevelPath n (loop-level n k X h) _ _

    module System {J : Type₁} (X : J → Pointed₀)
      (Step : (i j : J) → X i →∙ X j → Type₀)
      (unit : (i : J) → Step i i (idfun∙ (X i)))
      (compose : {i j l : J} {g : X j →∙ X l} {f : X i →∙ X j} →
        Step j l g → Step i j f → Step i l (g ∘∙ f)) where

      Space : ℕ → J → Pointed₀
      Space k i = (Ω^ k) (X i)

      Kill : (k : ℕ) (i : J) → typ (Space k i) → Type₁
      Kill k i x = T.∥ Σ[ j ∈ J ] Σ[ f ∈ (X i →∙ X j) ]
        Step i j f × (fst (Ω^→ k f) x ≡ pt (Space k j)) ∥₁

      Test : ℕ → Type₀ → Type₁
      Test k A = (i : J) (u : A → typ (Space k i)) →
        T.∥ Σ[ j ∈ J ] Σ[ f ∈ (X i →∙ X j) ] Step i j f ×
          ((a : A) → fst (Ω^→ k f) (u a) ≡ pt (Space k j)) ∥₁

      private
        module Glue {A B C : Type₀} (l : A → B) (r : A → C) (k : ℕ)
          (middle : Test (suc k) A) (left : Test k B) (right : Test k C)
          (i : J) (u : P.Pushout l r → typ (Space k i)) where
          goal = T.∥ Σ[ j ∈ J ] Σ[ f ∈ (X i →∙ X j) ] Step i j f ×
            ((a : P.Pushout l r) → fst (Ω^→ k f) (u a) ≡ pt (Space k j)) ∥₁

          seam : (j : J) (f : X i →∙ X j) (s : Step i j f) →
            ((b : B) → fst (Ω^→ k f) (u (P.inl b)) ≡ pt (Space k j)) →
            ((c : C) → fst (Ω^→ k f) (u (P.inr c)) ≡ pt (Space k j)) → goal
          seam j f s p q = T.map (λ { (t , g , v , e) → t , g ∘∙ f , compose v s ,
            λ a → cong (λ z → fst z (u a)) (Ω^→∘∙ k g f) ∙ paste t g e a }) (middle j loops)
            where
            w = fst (Ω^→ k f)
            path : (a : A) → w (u (P.inl (l a))) ≡ w (u (P.inr (r a)))
            path = λ a → cong (λ b → w (u b)) (P.push a)
            loops : A → typ (Space (suc k) j)
            loops = λ a → sym (p (l a)) ∙∙ path a ∙∙ q (r a)

            paste : (t : J) (g : X j →∙ X t) →
              ((a : A) → fst (Ω^→ (suc k) g) (loops a) ≡ refl) →
              (z : P.Pushout l r) → fst (Ω^→ k g) (w (u z)) ≡ pt (Space k t)
            paste t g e (P.inl b) = cong (fst (Ω^→ k g)) (p b) ∙ snd (Ω^→ k g)
            paste t g e (P.inr c) = cong (fst (Ω^→ k g)) (q c) ∙ snd (Ω^→ k g)
            paste t g e (P.push a m) = Edge.close (Ω^→ k g) (p (l a)) (path a) (q (r a)) (e a) m

          both : goal
          both = T.rec T.squash₁ (λ { (j , f , s , p) →
            T.rec T.squash₁ (λ { (t , g , v , q) → seam t (g ∘∙ f) (compose v s)
              (λ b → cong (λ z → fst z (u (P.inl b))) (Ω^→∘∙ k g f)
                ∙ cong (fst (Ω^→ k g)) (p b) ∙ snd (Ω^→ k g))
              (λ c → cong (λ z → fst z (u (P.inr c))) (Ω^→∘∙ k g f) ∙ q c) })
              (right j (λ c → fst (Ω^→ k f) (u (P.inr c)))) })
            (left i (λ b → u (P.inl b)))

      module At (n : ℕ) (level : (i : J) → isOfHLevel n (typ (X i)))
        (test : (k : ℕ) (i : J) (x : typ (Space k i)) → Kill k i x) where
        private
          build : {A : Type₀} → Presentation n A → (k : ℕ) → Test k A
          build void k i u = T.∣ i , idfun∙ (X i) , unit i , (λ { () }) ∣₁
          build point k i u = T.map (λ { (j , f , s , p) → j , f , s , λ { tt → p } }) (test k i (u tt))
          build (glue f g x y z) k = Glue.both f g k (build x (suc k)) (build y k) (build z k)
          build (cover f c x) k i u = T.map
            (λ { (j , g , s , p) → j , g , s , Iso.inv (elim.isIsoPrecompose f n
              (λ b → (fst (Ω^→ k g) (u b) ≡ pt (Space k j)) ,
                isOfHLevelPath n (loop-level n k (X j) (level j)) _ _) c) p })
            (build x k i (λ a → u (f a)))

        on-space : {A : Type₀} → Approx n A → (k : ℕ) → Test k A
        on-space a k i u = T.rec T.squash₁ (λ z → build z k i u) a

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath; isOfHLevelΣ)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω^→∘∙)
  open import FiniteApproximations using (Approx)
  open import LoopFiberBoundary using (δ; proj; triangle; module Loops; module Image)

  module Family {J : Type₁} (D : J → Pointed₀) (B : Pointed₀) (f : (i : J) → D i →∙ B) where
    private
      F : J → Pointed₀
      F = λ i → fiber∙ (f i)

    KillKernel : Type₁
    KillKernel = (k : ℕ) (i : J) (x : typ ((Ω^ k) (D i))) →
      fst (Ω^→ k (f i)) x ≡ pt ((Ω^ k) B) →
      T.∥ Σ[ j ∈ J ] Σ[ h ∈ (D i →∙ D j) ] (f j ∘∙ h ≡ f i) ×
        (fst (Ω^→ k h) x ≡ pt ((Ω^ k) (D j))) ∥₁

    Realize : Type₁
    Realize = (k : ℕ) (i : J) (y : typ ((Ω^ k) (Ω B))) →
      T.∥ Σ[ j ∈ J ] Σ[ h ∈ (D i →∙ D j) ] (f j ∘∙ h ≡ f i) ×
        (Σ[ z ∈ typ ((Ω^ k) (Ω (D j))) ] fst (Ω^→ k (Ω→ (f j))) z ≡ y) ∥₁

    private
      Step : (i j : J) → F i →∙ F j → Type₀
      Step i j h = h ∘∙ δ (f i) ≡ δ (f j)

      compose : {i j l : J} {g : F j →∙ F l} {h : F i →∙ F j} →
        Step j l g → Step i j h → Step i l (g ∘∙ h)
      compose {i} {g = g} {h = h} p q = ∘∙-assoc g h (δ (f i)) ∙ cong (g ∘∙_) q ∙ p

      module K = FiniteRefinement.System F Step (λ i → ∘∙-idʳ (δ (f i))) compose

    module Exact (clear : KillKernel) (extend : Realize) where
      private
        module At (k : ℕ) (i : J) (x : typ (K.Space k i)) where
          u = fst (Ω^→ k (proj (f i))) x
          finish : (j : J) (v : F i →∙ F j) → Step i j v →
            (y : typ ((Ω^ k) (Ω B))) → fst (Ω^→ k (δ (f j))) y ≡ fst (Ω^→ k v) x →
            K.Kill k i x
          finish j v t y r = T.map (λ { (l , h , e , z , p) →
            let w , _ , s = triangle h (f j) (f l) e in
            l , w ∘∙ v , compose s t ,
            cong (λ m → fst m x) (Ω^→∘∙ k w v)
              ∙ cong (fst (Ω^→ k w)) (sym r)
              ∙ cong (λ m → fst m y) (sym (Ω^→∘∙ k w (δ (f j))) ∙ cong (Ω^→ k) s)
              ∙ cong (fst (Ω^→ k (δ (f l)))) (sym p) ∙ Image.zero-boundary k (f l) z })
            (extend k j y)

          reduce : (j : J) (h : D i →∙ D j) → f j ∘∙ h ≡ f i →
            fst (Ω^→ k h) u ≡ pt ((Ω^ k) (D j)) → K.Kill k i x
          reduce j h e p = let v , q , t = triangle h (f i) (f j) e
                               y , r = Image.boundary k (f j) (fst (Ω^→ k v) x)
                                 (cong (λ m → fst m x) (sym (Ω^→∘∙ k (proj (f j)) v)
                                   ∙ cong (Ω^→ k) q ∙ Ω^→∘∙ k h (proj (f i))) ∙ p)
                           in finish j v t y r

          clears : K.Kill k i x
          clears = T.rec T.squash₁ (λ { (j , h , e , p) → reduce j h e p })
            (clear k i u (Loops.kernel k (f i) x))

      on-space : {X : Type₀} (n : ℕ) → ((i : J) → isOfHLevel n (typ (D i))) →
        isOfHLevel n (typ B) → Approx n X → (i : J) (a : X → typ (Ω B)) →
        T.∥ Σ[ j ∈ J ] ((x : X) → fst (δ (f j)) (a x) ≡ pt (F j)) ∥₁
      on-space n h d c i a = T.map (λ { (j , v , t , p) →
        j , λ x → sym (cong (λ m → fst m (a x)) t) ∙ p x })
        (K.At.on-space n (λ j → isOfHLevelΣ n (h j) (λ _ → isOfHLevelPath n d _ _))
          At.clears c 0 i (λ x → fst (δ (f i)) (a x)))

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isOfHLevelPath)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr')
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; GroupHom≡)
open import FiniteApproximations using (Approx)
open import LoopFiberBoundary using (recover)
open import LoopCoefficients
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom; AbGroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

record Frames (V : Ab) : Type₂ where
  constructor frames
  field
    Frame : Type₁
    space : Frame → Ab
    read : (i : Frame) → AbGroupHom (space i) V
    initial : Frame

  Arrow : Frame → Frame → Type₀
  Arrow i j = Σ[ h ∈ AbGroupHom (space i) (space j) ] compGroupHom h (read j) ≡ read i

  field
    clear : (i : Frame) (x : fst (space i)) → fst (read i) x ≡ AbGroupStr.0g (snd V) →
      Σ[ j ∈ Frame ] Σ[ h ∈ AbGroupHom (space i) (space j) ] (compGroupHom h (read j) ≡ read i) ×
        (fst h x ≡ AbGroupStr.0g (snd (space j)))
    adjoin : (i : Frame) (v : fst V) →
      Σ[ j ∈ Frame ] Arrow i j × (Σ[ x ∈ fst (space j) ] fst (read j) x ≡ v)

module For (V : Ab) (spans : Frames V) where
  open Frames spans
  record Fine (F : Action) : Type₁ where
    field
      erase : (i : Frame) (x : typ (K F (space i))) → fst (map F (read i)) x ≡ pt (K F V) →
        T.∥ Σ[ j ∈ Frame ] Σ[ a ∈ Arrow i j ] (fst (map F (fst a)) x ≡ pt (K F (space j))) ∥₁
      onto : (i : Frame) (y : typ (K F V)) →
        T.∥ Σ[ j ∈ Frame ] Arrow i j × (Σ[ z ∈ typ (K F (space j)) ] fst (map F (read j)) z ≡ y) ∥₁
  open Fine

  private
    module Transfer {F G : Action} (e : Compare F G) (h : Fine F) where
      out : (W : Ab) → typ (K F W) → typ (K G W)
      out W = fst (fst (iso e W))
      back : (W : Ab) → typ (K G W) → typ (K F W)
      back W = invEq (fst (iso e W))
      section : (W : Ab) (y : typ (K G W)) → out W (back W y) ≡ y
      section = λ W → secEq (fst (iso e W))
      pointed : (W : Ab) → out W (pt (K F W)) ≡ pt (K G W)
      pointed = λ W → snd (iso e W)

      zero-test : (x : typ (K F V)) → out V x ≡ pt (K G V) → x ≡ pt (K F V)
      zero-test x p = sym (retEq (fst (iso e V)) x)
        ∙ cong (back V) (p ∙ sym (pointed V)) ∙ retEq (fst (iso e V)) _

      move : Fine G
      erase move i x p = T.map (λ { (j , a , q) → j , a ,
        cong (fst (map G (fst a))) (sym (section (space i) x))
        ∙ sym (cong (λ m → fst m (back (space i) x)) (natural e (fst a)))
        ∙ cong (out (space j)) q ∙ pointed (space j) })
        (erase h i (back (space i) x) (zero-test _ (cong (λ m → fst m (back (space i) x)) (natural e (read i))
          ∙ cong (fst (map G (read i))) (section (space i) x) ∙ p)))
      onto move i y = T.map (λ { (j , a , z , p) → j , a , out (space j) z ,
        sym (cong (λ m → fst m z) (natural e (read j))) ∙ cong (out V) p ∙ section V y })
        (onto h i (back V y))

    connected : (F : Action) → ((W : Ab) (x y : typ (K F W)) → T.∥ x ≡ y ∥₁) → Fine F
    erase (connected F c) i x p = T.map (λ q → i , (idGroupHom , GroupHom≡ refl) , q)
      (c (space i) (fst (map F idGroupHom) x) (pt (K F (space i))))
    onto (connected F c) i y = T.map (λ q → i , (idGroupHom , GroupHom≡ refl) , pt (K F (space i)) , q)
      (c V (fst (map F (read i)) (pt (K F (space i)))) y)

    above : (k : ℕ) (W : Ab) → isProp (typ (K (loops (suc k) (em 0)) W))
    above zero W = hLevelEM W 0 _ _
    above (suc k) W = isOfHLevelPath 1 (above k W) _ _

    bottom : Fine (em 0)
    erase bottom i x p = let j , h , e , q = clear i x p in T.∣ j , (h , e) , q ∣₁
    onto bottom i y = T.∣ adjoin i y ∣₁

  exact : (n k : ℕ) → Fine (loops k (em n))
  exact zero zero = bottom
  exact zero (suc k) = connected _ (λ W x y → T.∣ above k W x y ∣₁)
  exact (suc n) zero = connected _ λ W x y → Tr.rec {n = 1} T.squash₁ (λ p → T.∣ p ∣₁)
    (fst (isConnectedPath 1 (isConnectedSubtr' n 2 (isConnectedEM (suc n))) x y))
  exact (suc n) (suc k) = Transfer.move (desuspend n k) (exact n k)

  module At (n : ℕ) where
    private
      module R = FiberRefinement.Family (λ i → K (em n) (space i)) (K (em n) V)
        (λ i → map (em n) (read i))

    private
      kernel : R.KillKernel
      kernel k i x p = T.map (λ { (j , (h , e) , q) → j , map (em n) h ,
        (compose n h (read j) ∙ cong (map (em n)) e) , q })
        (erase (exact n k) i x p)

      lifts : R.Realize
      lifts k i y = T.map (λ { (j , (h , e) , z , q) → j , map (em n) h ,
        (compose n h (read j) ∙ cong (map (em n)) e) , z , q })
        (onto (subst Fine (sym (shift k (em n))) (exact n (suc k))) i y)

    private module E = R.Exact kernel lifts

    factor : {X : Type₀} → Approx (suc (suc n)) X → (u : X → typ (Ω (K (em n) V))) →
      T.∥ Σ[ j ∈ Frame ] Σ[ v ∈ (X → typ (Ω (K (em n) (space j)))) ]
        ((x : X) → fst (Ω→ (map (em n) (read j))) (v x) ≡ u x) ∥₁
    factor c u = T.map (λ { (j , p) → j , (λ x → fst (recover (map (em n) (read j)) (u x) (p x))) ,
      λ x → snd (recover (map (em n) (read j)) (u x) (p x)) })
      (E.on-space (suc (suc n)) (λ i → hLevelEM (space i) n) (hLevelEM V n) c initial u)
