{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeSecondary where

-- Cert checks the primary identities by Adem reduction. W interprets
-- them in graded cohomology. On applies them to the cofiber of x.
module Cert where
  -- For the bottom class x of Cη the four relations on x in the first
  -- stage are Sq¹, Sq³, Sq⁴ and Sq⁴Sq². The next five rows vanish after
  -- this substitution. Their degree-11 relation already holds in the free
  -- module on e₁, e₃, e₄ and e₆, before substituting operations on x.
  --
  -- These are identities of primary operations. Realizing the secondary
  -- operations on a homotopy fiber, evaluating them on a cone and bounding
  -- their indeterminacy are separate steps towards detecting iν̄.

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; move4)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  import HopfInvariantOne.Algebra.AdemWordCancellation as C
  import HopfInvariantOne.Algebra.PrimaryAdem as Primary

  data Generator : Type where
    e₁ e₃ e₄ e₆ : Generator

  -- Each row is linear. Compute it either on x or one column at a time.
  module Rows {ℓ} {A : Type ℓ} (sq : ℕ → A → A) (add : A → A → A)
              (e : Generator → A) where
    private
      infixr 6 _⊞_
      _⊞_ = add
    R₄ R₅ R₇ R₈ R₁₀ : A
    R₄  = sq 1 (e e₃)
    R₅  = sq 1 (e e₄) ⊞ sq 2 (e e₃) ⊞ sq 4 (e e₁)
    R₇  = sq 1 (e e₆) ⊞ sq 4 (e e₃)
    R₈  = sq 2 (e e₆) ⊞ sq 4 (e e₄) ⊞ sq 7 (e e₁)
    R₁₀ = sq 4 (e e₆) ⊞ sq 6 (sq 3 (e e₁)) ⊞ sq 7 (e e₃)

    relation : A
    relation = sq 1 R₁₀ ⊞ sq 2 (sq 1 R₈) ⊞ sq 4 R₇ ⊞ sq 6 R₅ ⊞ sq 7 R₄

  -- Words are written outermost first. The empty word acts as the identity,
  -- whereas the empty list of words denotes zero.
  prefix : ℕ → List Word → List Word
  prefix n = map (n ∷_)

  bottom : Generator → List Word
  bottom e₁ = (1 ∷ []) ∷ []
  bottom e₃ = (3 ∷ []) ∷ []
  bottom e₄ = (4 ∷ []) ∷ []
  bottom e₆ = (4 ∷ 2 ∷ []) ∷ []

  column : Generator → Generator → List Word
  column e₁ e₁ = [] ∷ []
  column e₃ e₃ = [] ∷ []
  column e₄ e₄ = [] ∷ []
  column e₆ e₆ = [] ∷ []
  column _  _  = []

  module OnBottom = Rows prefix _++_ bottom
  module Column (i : Generator) = Rows prefix _++_ (column i)

  Cancels : List Word → Type
  Cancels ws = C.normal-parity 5 ws ≡ []

  row₄ : Cancels OnBottom.R₄
  row₄ = refl
  row₅ : Cancels OnBottom.R₅
  row₅ = refl
  row₇ : Cancels OnBottom.R₇
  row₇ = refl
  row₈ : Cancels OnBottom.R₈
  row₈ = refl
  row₁₀ : Cancels OnBottom.R₁₀
  row₁₀ = refl

  syzygy : (i : Generator) → Cancels (Column.relation i)
  syzygy e₁ = refl
  syzygy e₃ = refl
  syzygy e₄ = refl
  syzygy e₆ = refl

  -- Apply the same Rows definition to syntax, lists of words and the
  -- actual action. This keeps all three interpretations in agreement.
  private
    data Term : Type where
      var : Generator → Term
      apply : ℕ → Term → Term
      plus : Term → Term → Term

    module T = Rows apply plus var

    words : (Generator → List Word) → Term → List Word
    words f (var i) = f i
    words f (apply n t) = prefix n (words f t)
    words f (plus t u) = words f t ++ words f u

  -- Interpret every certificate in any mod-two action satisfying Adem.
  module At {ℓ} (G : AbGroup ℓ) (act : Primary.SquareAction G)
      (twice-zero : (x : G .fst) →
        AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
    module Sem = C.At G act twice-zero
    vanishes : (x : G .fst) {ws : List Word} → Cancels ws →
               Sem.With.read x ws ≡ AbGroupStr.0g (G .snd)
    vanishes x {ws} = Sem.With.cancels x 5 ws

    open AbGroupStr (snd G) using (0g; _+_; +IdL; +IdR; +Assoc; +Comm)
    open Primary.SquareAction act using (Sq)

    sq : ℕ → G .fst → G .fst
    sq n = fst (Sq n)

    private
      open Sem.With using (read)

      eval : (Generator → G .fst) → Term → G .fst
      eval e (var i) = e i
      eval e (apply n t) = sq n (eval e t)
      eval e (plus t u) = eval e t + eval e u

      read-prefix : (x : G .fst) (n : ℕ) (ws : List Word) →
        sq n (read x ws) ≡ read x (prefix n ws)
      read-prefix x n [] = IsGroupHom.pres1 (snd (Sq n))
      read-prefix x n (w ∷ ws) = IsGroupHom.pres· (snd (Sq n)) _ _
        ∙ cong (_ +_) (read-prefix x n ws)

      read-++ : (x : G .fst) (us vs : List Word) →
        read x us + read x vs ≡ read x (us ++ vs)
      read-++ x [] vs = +IdL _
      read-++ x (u ∷ us) vs = sym (+Assoc _ _ _) ∙ cong (_ +_) (read-++ x us vs)

      interpret : (x : G .fst) (f : Generator → List Word) (t : Term) →
        eval (λ i → read x (f i)) t ≡ read x (words f t)
      interpret x f (var i) = refl
      interpret x f (apply n t) = cong (sq n) (interpret x f t)
        ∙ read-prefix x n (words f t)
      interpret x f (plus t u) = cong₂ _+_ (interpret x f t) (interpret x f u)
        ∙ read-++ x (words f t) (words f u)

      _⊕_ : (Generator → G .fst) → (Generator → G .fst) → Generator → G .fst
      (e ⊕ f) i = e i + f i

      linear : (e f : Generator → G .fst) (t : Term) →
        eval (e ⊕ f) t ≡ eval e t + eval f t
      linear e f (var i) = refl
      linear e f (apply n t) = cong (sq n) (linear e f t)
        ∙ IsGroupHom.pres· (snd (Sq n)) _ _
      linear e f (plus t u) = cong₂ _+_ (linear e f t) (linear e f u)
        ∙ move4 _ _ _ _ _+_ +Assoc +Comm

    module Bottom (x : G .fst) where
      e : Generator → G .fst
      e e₁ = sq 1 x
      e e₃ = sq 3 x
      e e₄ = sq 4 x
      e e₆ = sq 4 (sq 2 x)
      module R = Rows sq _+_ e

      private
        inputs : (λ i → read x (bottom i)) ≡ e
        inputs = funExt λ { e₁ → +IdR _ ; e₃ → +IdR _ ; e₄ → +IdR _ ; e₆ → +IdR _ }

        close : (t : Term) → Cancels (words bottom t) → eval e t ≡ 0g
        close t c = cong (λ f → eval f t) (sym inputs) ∙ interpret x bottom t
          ∙ vanishes x {ws = words bottom t} c

      R₄-zero : R.R₄ ≡ 0g
      R₄-zero = close T.R₄ row₄
      R₅-zero : R.R₅ ≡ 0g
      R₅-zero = close T.R₅ row₅
      R₇-zero : R.R₇ ≡ 0g
      R₇-zero = close T.R₇ row₇
      R₈-zero : R.R₈ ≡ 0g
      R₈-zero = close T.R₈ row₈
      R₁₀-zero : R.R₁₀ ≡ 0g
      R₁₀-zero = close T.R₁₀ row₁₀

    module Free (e : Generator → G .fst) where
      module R = Rows sq _+_ e

      private
        axis : Generator → Generator → G .fst
        axis i j = read (e i) (column i j)

        -- Split the simultaneous input into the four independent columns.
        split : (axis e₁ ⊕ (axis e₃ ⊕ (axis e₄ ⊕ axis e₆))) ≡ e
        split = funExt λ where
          e₁ → cong (axis e₁ e₁ +_) (+IdL _ ∙ +IdL _) ∙ +IdR _ ∙ +IdR _
          e₃ → +IdL _ ∙ cong (axis e₃ e₃ +_) (+IdL 0g) ∙ +IdR _ ∙ +IdR _
          e₄ → +IdL _ ∙ +IdL _ ∙ +IdR _ ∙ +IdR _
          e₆ → +IdL _ ∙ +IdL _ ∙ +IdL _ ∙ +IdR _

        kernel : (Generator → G .fst) → Type ℓ
        kernel f = eval f T.relation ≡ 0g

        axis-zero : (i : Generator) → kernel (axis i)
        axis-zero i = interpret (e i) (column i) T.relation
          ∙ vanishes (e i) {ws = Column.relation i} (syzygy i)

        combine : (i : Generator) (f : Generator → G .fst) → kernel f → kernel (axis i ⊕ f)
        combine i f p = linear (axis i) f T.relation ∙ cong₂ _+_ (axis-zero i) p ∙ +IdL _

      relation-zero : R.relation ≡ 0g
      relation-zero = subst kernel split
        (combine e₁ (axis e₃ ⊕ (axis e₄ ⊕ axis e₆))
          (combine e₃ (axis e₄ ⊕ axis e₆) (combine e₄ (axis e₆) (axis-zero e₆))))

      reduce : R.R₄ ≡ 0g → R.R₅ ≡ 0g → R.R₇ ≡ 0g → R.R₈ ≡ 0g → sq 1 R.R₁₀ ≡ 0g
      reduce a b c d = sym (+IdR _) ∙ cong (_ +_) (sym rest) ∙ relation-zero
        where
        kill : (n : ℕ) {y : G .fst} → y ≡ 0g → sq n y ≡ 0g
        kill n p = cong (sq n) p ∙ IsGroupHom.pres1 (snd (Sq n))
        join : {y z : G .fst} → y ≡ 0g → z ≡ 0g → y + z ≡ 0g
        join p q = cong₂ _+_ p q ∙ +IdL _
        rest : sq 2 (sq 1 R.R₈) + (sq 4 R.R₇ + (sq 6 R.R₅ + sq 7 R.R₄)) ≡ 0g
        rest = join (kill 2 (kill 1 d)) (join (kill 4 c) (join (kill 6 b) (kill 7 a)))

module W where
  -- The first three stages for a class of degree 10. The five relations
  -- land one degree above their corresponding secondary operations.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed using (Pointed₀)
  open import Cubical.Data.Nat.Base using (suc)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
  open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
  import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
  import HopfInvariantOne.Geometry.ExpressionsIntoTotal as Unshifted
  import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Shifted
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
  import HopfInvariantOne.SteenrodSource.TotalAdem as Adem

  open EMCoordinates

  first : EMCoordinates
  first .count = 4
  first .degree (0 , _) = 11
  first .degree (1 , _) = 13
  first .degree (2 , _) = 14
  first .degree (suc (suc (suc _)) , _) = 16

  second : EMCoordinates
  second .count = 5
  second .degree (0 , _) = 13
  second .degree (1 , _) = 14
  second .degree (2 , _) = 16
  second .degree (3 , _) = 17
  second .degree (suc (suc (suc (suc _))) , _) = 19

  module P = Gr.Expressions (Fin 1) (λ _ → 10)
  module E = Gr.Expressions (Fin 4) (degree first)
  module T = Gr.Expressions (Fin 5) (degree second)

  primary : (i : Fin 4) → P.Term (degree first i)
  primary (0 , _) = P.square 1 (P.generator fzero)
  primary (1 , _) = P.square 3 (P.generator fzero)
  primary (2 , _) = P.square 4 (P.generator fzero)
  primary (suc (suc (suc _)) , _) = P.square 4 (P.square 2 (P.generator fzero))

  private
    e₁ = E.generator fzero
    e₃ = E.generator (fsuc fzero)
    e₄ = E.generator (fsuc (fsuc fzero))
    e₆ = E.generator (fsuc (fsuc (fsuc fzero)))

  relation : (j : Fin 5) → E.Term (suc (degree second j))
  relation (0 , _) = E.square 1 e₃
  relation (1 , _) = E.sum (E.square 1 e₄) (E.sum (E.square 2 e₃) (E.square 4 e₁))
  relation (2 , _) = E.sum (E.square 1 e₆) (E.square 4 e₃)
  relation (3 , _) = E.sum (E.square 2 e₆) (E.sum (E.square 4 e₄) (E.square 7 e₁))
  relation (suc (suc (suc (suc _))) , _) =
    E.sum (E.square 4 e₆) (E.sum (E.square 6 (E.square 3 e₁)) (E.square 7 e₃))

  third : T.Term 20
  third = T.sum (T.square 1 (T.generator (fsuc (fsuc (fsuc (fsuc fzero))))))
    (T.sum (T.square 2 (T.square 1 (T.generator (fsuc (fsuc (fsuc fzero))))))
    (T.sum (T.square 4 (T.generator (fsuc (fsuc fzero))))
    (T.sum (T.square 6 (T.generator (fsuc fzero))) (T.square 7 (T.generator fzero)))))

  module _ (X : Pointed₀) where
    private
      H = CohomologySquares X
      module M = Ops.Construction (X .fst) using (total)
      module A = Adem.Construction (X .fst) using (action)
      module C = Cert.At M.total A.action (Exp.At.double-zero (X .fst))
      module V = Embed.At X using (embed; faithful)
      module U = Unshifted.At X (Fin 1) (λ _ → 10)
      module R = Unshifted.At X (Fin 4) (degree first)
      module S = Shifted.At X (Fin 5) (degree second)

    -- The degree-21 identity holds before any substitution for the four
    -- inputs. The shift accounts for the boundary in the realization.
    module At (g : E.Generators H) where
      columns : T.Generators (Gr.shift H)
      columns j = E.evaluate H g (relation j)

      private
        value : Cert.Generator → M.total .fst
        value Cert.e₁ = V.embed 11 .fst (g fzero)
        value Cert.e₃ = V.embed 13 .fst (g (fsuc fzero))
        value Cert.e₄ = V.embed 14 .fst (g (fsuc (fsuc fzero)))
        value Cert.e₆ = V.embed 16 .fst (g (fsuc (fsuc (fsuc fzero))))

      abstract
        closes : T.evaluate (Gr.shift H) columns third ≡ 0ₕ∙ 21
        closes = V.faithful 21 _ _ (S.comparison columns third
          ∙ cong (λ v → S.evaluate v third) (funExt λ j → R.comparison g (relation j))
          ∙ C.Free.relation-zero value ∙ sym (IsGroupHom.pres1 (V.embed 21 .snd)))

    -- Substitution of the actual primary operations is unshifted.
    module Bottom (x : coHomRed 10 ℤ/2 X) where
      g : E.Generators H
      g i = P.evaluate H (λ _ → x) (primary i)

      private
        module B = C.Bottom (V.embed 10 .fst x)
        inputs : Fin 4 → M.total .fst
        inputs i = U.evaluate (λ _ → V.embed 10 .fst x) (primary i)

        zero : (j : Fin 5) → R.evaluate inputs (relation j) ≡ AbGroupStr.0g (M.total .snd)
        zero (0 , _) = B.R₄-zero
        zero (1 , _) = B.R₅-zero
        zero (2 , _) = B.R₇-zero
        zero (3 , _) = B.R₈-zero
        zero (suc (suc (suc (suc _))) , _) = B.R₁₀-zero

      abstract
        vanishes : (j : Fin 5) → At.columns g j ≡ 0ₕ∙ (suc (degree second j))
        vanishes j = V.faithful (suc (degree second j)) _ _ (R.comparison g (relation j)
          ∙ cong (λ v → R.evaluate v (relation j))
                 (funExt λ i → U.comparison (λ _ → x) (primary i))
          ∙ zero j ∙ sym (IsGroupHom.pres1 (V.embed (suc (degree second j)) .snd)))

-- A secondary obstruction for a complex with cells in degrees 10,12,19,20.
-- Work on the ordinary cofiber of x : X → K(ℤ/2,10). Its connecting
-- homomorphism contains the five relations. Four vanish by gaps, and
-- the fifth vanishes by the degree-21 identity and injectivity of Sq¹.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-map∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom; module Connecting)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares; pullback)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift

K = EM∙ ℤ/2 10
u : coHomRed 10 ℤ/2 K
u = ∣ idfun∙ K ∣₂

d = EM.EMCoordinates.degree W.first
r = EM.EMCoordinates.degree W.second

H : ℕ → Pointed₀ → Type₀
H n X = coHomRed n ℤ/2 X

Gap : Pointed₀ → ℕ → Type₀
Gap X n = (y : H n X) → y ≡ 0ₕ∙ n

private
  module B = W.Bottom K u
  module A (X : Pointed₀) (n : ℕ) = AbGroupStr (snd (coHomRedGr n ℤ/2 X))

  after : {X : Pointed₀} (n i : ℕ) {y : H n X} → y ≡ 0ₕ∙ n → SqRed⁺ n i y ≡ 0ₕ∙ (n + i)
  after {X} n i p = cong (SqRed⁺ n i) p ∙ IsGroupHom.pres1 (snd (SqRed⁺Hom {A = X} n i))

  j₁₀ : Fin 5
  j₁₀ = 4 , tt

module On {X : Pointed₀} (x : X →∙ K)
  (g₁ : Gap X 11) (g₃ : Gap X 13) (g₄ : Gap X 14) (g₆ : Gap X 16)
  (g₇ : Gap X 17) (g₈ : Gap X 18)
  (inject : (y : H 19 X) → SqRed⁺ 19 1 y ≡ 0ₕ∙ 20 → y ≡ 0ₕ∙ 19)
  (primary : (θ : H 20 K) → coHomFun∙ 20 x θ ≡ 0ₕ∙ 20) where
  module C = PointedArrow x
  private
    Y = C.Cofiber
    module L (n : ℕ) = LES.Sequence x ℤ/2 n

    gap : (i : Fin 4) → Gap X (d i)
    gap (0 , _) = g₁
    gap (1 , _) = g₃
    gap (2 , _) = g₄
    gap (suc (suc (suc _)) , _) = g₆

    Coordinate : Fin 4 → Type₀
    Coordinate i = Σ[ z ∈ H (d i) Y ] coHomFun∙ (d i) C.quotient z ≡ B.g i

  Choices = (i : Fin 4) → Coordinate i

  abstract
    exists : PT.∥ Choices ∥₁
    exists = Lift.finite-choice Coordinate (λ i →
      Exact.Exact.kernel-to-image x ℤ/2 (d i) (B.g i) (gap i _))

  module Chosen (l : Choices) where
    e : W.E.Generators (CohomologySquares Y)
    e i = fst (l i)
    module R = W.At Y e
    final : H 20 Y
    final = R.columns j₁₀

    private
      abstract
        cycles : (j : Fin 5) → coHomFun∙ (suc (r j)) C.quotient (R.columns j) ≡ 0ₕ∙ (suc (r j))
        cycles j = W.E.map-evaluation (pullback C.quotient) e (W.relation j)
          ∙ W.E.generators-evaluation (CohomologySquares K) _ B.g (λ i → snd (l i)) (W.relation j)
          ∙ B.vanishes j

        drop : (j : Fin 5) → Gap X (r j) → R.columns j ≡ 0ₕ∙ (suc (r j))
        drop j off = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p
          ∙ cong (fst (L.connecting (r j))) (off v) ∙ IsGroupHom.pres1 (snd (L.connecting (r j))) })
          (L.kernel-quotient-image-connecting (r j) (R.columns j) (cycles j))

        closed : SqRed⁺ 20 1 final ≡ 0ₕ∙ 21
        closed = sym (A.+IdR Y 21 _) ∙ cong (A._+_ Y 21 (SqRed⁺ 20 1 final)) (sym rest) ∙ R.closes
          where
          open A Y 21 using (+IdL; 0g) renaming (_+_ to _⊞_)
          rest : SqRed⁺ 19 2 (SqRed⁺ 18 1 (R.columns (3 , tt)))
            ⊞ (SqRed⁺ 17 4 (R.columns (2 , tt)) ⊞
              (SqRed⁺ 15 6 (R.columns (1 , tt)) ⊞ SqRed⁺ 14 7 (R.columns (0 , tt)))) ≡ 0g
          rest = cong₂ _⊞_ (after 19 2 (after 18 1 (drop (3 , tt) g₇)))
            (cong₂ _⊞_ (after 17 4 (drop (2 , tt) g₆))
              (cong₂ _⊞_ (after 15 6 (drop (1 , tt) g₄)) (after 14 7 (drop (0 , tt) g₃))
                ∙ +IdL 0g) ∙ +IdL 0g) ∙ +IdL 0g

    abstract
      vanishes : final ≡ 0ₕ∙ 20
      vanishes = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p
        ∙ cong (fst (L.connecting 19)) (inject v (L.connecting-injective-if-restriction-zero 20
          primary (SqRed⁺ 19 1 v) (sym (Connecting.Sq-connecting x 19 1 v)
            ∙ cong (SqRed⁺ 20 1) p ∙ closed))) ∙ IsGroupHom.pres1 (snd (L.connecting 19)) })
        (L.kernel-quotient-image-connecting 19 final (cycles j₁₀))

  -- Evaluate the last row on a map of pairs. On Ca only the term
  -- Sq⁴ e₆ remains. The restriction of e₆ to the lower complex is
  -- determined by x, independently of any choices of relative classes.
  module Compare {D Z : Pointed₀} (a : D →∙ Z)
    (j : D →∙ X) (y : Z →∙ K) (square : (v : typ D) → fst y (fst a v) ≡ fst x (fst j v))
    (nz : ¬ (SqRed⁺ 12 4 (SqRed⁺ 10 2 ∣ y ∣₂) ≡ 0ₕ∙ 16)) where
    module Q = PointedArrow a
    private
      T = Q.Cofiber
      b : T →∙ Y
      b = cofiber-map∙ (fst a) (fst x) (fst j) (fst y) square

      module D (l : Choices) where
        module M = Chosen l
        f : W.E.Generators (CohomologySquares T)
        f i = coHomFun∙ (d i) b (M.e i)

        abstract
          lower : ¬ (coHomFun∙ 16 Q.quotient (f (3 , tt)) ≡ 0ₕ∙ 16)
          lower z = nz (sym restrict ∙ z)
            where
            module P = Exact.Functor ℤ/2 16
            restrict : coHomFun∙ 16 Q.quotient (f (3 , tt)) ≡ SqRed⁺ 12 4 (SqRed⁺ 10 2 ∣ y ∣₂)
            restrict = P.compose Q.quotient b (M.e (3 , tt))
              ∙ P.homotopy (b ∘∙ Q.quotient) (C.quotient ∘∙ y) (λ _ → refl) (M.e (3 , tt))
              ∙ sym (P.compose y C.quotient (M.e (3 , tt)))
              ∙ cong (coHomFun∙ 16 y) (snd (l (3 , tt)))
              ∙ SqRed⁺-natural 12 4 y (SqRed⁺ 10 2 u)
              ∙ cong (SqRed⁺ 12 4) (SqRed⁺-natural 10 2 y u
                 ∙ cong (SqRed⁺ 10 2) (cong ∣_∣₂ (∘∙-idʳ y)))

          upper : Gap T 11 → Gap T 13 → SqRed⁺ 16 4 (f (3 , tt)) ≡ 0ₕ∙ 20
          upper one three = sym (A.+IdR T 20 _) ∙ cong (A._+_ T 20 (SqRed⁺ 16 4 (f (3 , tt))))
            (sym (cong₂ (A._+_ T 20) (after 14 6 (after 11 3 (one (f (0 , tt)))))
              (after 13 7 (three (f (1 , tt)))) ∙ A.+IdL T 20 _))
            ∙ sym (W.E.map-evaluation (pullback b) M.e (W.relation j₁₀))
            ∙ cong (coHomFun∙ 20 b) M.vanishes ∙ IsGroupHom.pres1 (snd (coHomHom∙ 20 b))

    abstract
      obstruction : Gap T 11 → Gap T 13 →
        ((w : H 16 T) → ¬ (coHomFun∙ 16 Q.quotient w ≡ 0ₕ∙ 16) → ¬ (SqRed⁺ 16 4 w ≡ 0ₕ∙ 20)) → ⊥
      obstruction one three detect = PT.rec isProp⊥
        (λ l → detect (D.f l (3 , tt)) (D.lower l) (D.upper l one three)) exists
